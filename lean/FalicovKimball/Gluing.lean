/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import FalicovKimball.Defs.Multiscale
public import FalicovKimball.TorusGas
public import FalicovKimball.ShearerAndIso

/-!
# Track B: Regional Gluing Lower Bounds (Propositions 4.1 and 4.2)

Proves:
- Random-shift boundary-layer geometry eqs. (4.1)-(4.2);
- Proposition 4.1 (`proposition_4_1`, electron-rich regions);
- Proposition 4.2 (`proposition_4_2`, heavy-rich regions).
-/

@[expose] public section

namespace FalicovKimball

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! ### 1. Basic Matrix, Density-Matrix, Entropy, and Mixture Helpers -/

private lemma card_torus (d L : ℕ) [NeZero L] :
    Fintype.card (Torus d L) = L ^ d := by
  simp [Torus, Fintype.card_fun, ZMod.card]

private lemma card_univ_torus (d L : ℕ) [NeZero L] :
    (Finset.univ : Finset (Torus d L)).card = L ^ d := by
  rw [Finset.card_univ, card_torus]

private lemma torus_card_pos (d L : ℕ) [NeZero L] :
    (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := by
  exact_mod_cast pow_pos (NeZero.pos L) d

private lemma diagReal_conjTranspose {ι : Type*} [DecidableEq ι] (φ : ι → ℝ) :
    (diagReal φ)ᴴ = diagReal φ := by
  ext x y
  by_cases h : x = y
  · subst h; simp [diagReal, Matrix.conjTranspose_apply, Matrix.diagonal]
  · simp [diagReal, Matrix.conjTranspose_apply, Matrix.diagonal, h, Ne.symm h]

private lemma projMatrix_conjTranspose {ι : Type*} [DecidableEq ι] (B : Finset ι) :
    (projMatrix B)ᴴ = projMatrix B := by
  ext x y
  by_cases h : x = y
  · subst h; by_cases hx : x ∈ B <;> simp [projMatrix, Matrix.conjTranspose_apply, Matrix.diagonal, hx]
  · simp [projMatrix, Matrix.conjTranspose_apply, Matrix.diagonal, h, Ne.symm h]

private lemma projMatrix_eq_diagReal {ι : Type*} [DecidableEq ι] (B : Finset ι) :
    projMatrix B = diagReal (fun x => if x ∈ B then (1 : ℝ) else 0) := by
  ext x y
  by_cases h : x = y
  · subst h; by_cases hx : x ∈ B <;> simp [projMatrix, diagReal, Matrix.diagonal, hx]
  · simp [projMatrix, diagReal, Matrix.diagonal, h]

private lemma diagReal_mul_diagReal {ι : Type*} [Fintype ι] [DecidableEq ι] (φ ψ : ι → ℝ) :
    diagReal φ * diagReal ψ = diagReal (fun x => φ x * ψ x) := by
  ext x y
  by_cases h : x = y <;> simp [diagReal, Matrix.diagonal_mul_diagonal, h]

private lemma projMatrix_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Finset ι) :
    projMatrix B * projMatrix B = projMatrix B := by
  ext x y
  by_cases h : x = y <;> by_cases hx : x ∈ B <;>
    simp [projMatrix, Matrix.diagonal_mul_diagonal, h, hx]

private lemma projMatrix_univ {ι : Type*} [DecidableEq ι] [Fintype ι] :
    projMatrix (Finset.univ : Finset ι) = 1 := by
  ext x y
  by_cases h : x = y <;> simp [projMatrix, Matrix.diagonal, Matrix.one_apply, h]

private lemma projMatrix_empty {ι : Type*} [DecidableEq ι] :
    projMatrix (∅ : Finset ι) = 0 := by
  ext x y
  simp [projMatrix, Matrix.diagonal]

private lemma diagReal_one {ι : Type*} [DecidableEq ι] :
    diagReal (fun _ : ι => (1 : ℝ)) = 1 := by
  ext x y
  by_cases h : x = y <;> simp [diagReal, Matrix.diagonal, Matrix.one_apply, h]

private lemma diagReal_zero {ι : Type*} [DecidableEq ι] :
    diagReal (fun _ : ι => (0 : ℝ)) = 0 := by
  ext x y
  simp [diagReal, Matrix.diagonal]

private lemma diagReal_mul_projMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → ℝ) (B : Finset ι) :
    diagReal φ * projMatrix B = diagReal (fun x => if x ∈ B then φ x else 0) := by
  rw [projMatrix_eq_diagReal, diagReal_mul_diagReal]
  congr 1; funext x; split_ifs <;> ring

private lemma projMatrix_mul_diagReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Finset ι) (φ : ι → ℝ) :
    projMatrix B * diagReal φ = diagReal (fun x => if x ∈ B then φ x else 0) := by
  rw [projMatrix_eq_diagReal, diagReal_mul_diagReal]
  congr 1; funext x; split_ifs <;> ring

private lemma diagReal_mul_matrix_mul_diagReal_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → ℝ) (M : Matrix ι ι ℂ) (x y : ι) :
    (diagReal φ * M * diagReal φ) x y = (φ x : ℂ) * M x y * (φ y : ℂ) := by
  simp [diagReal, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]

private lemma projMatrix_mul_matrix_mul_projMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Finset ι) (M : Matrix ι ι ℂ) (x y : ι) :
    (projMatrix B * M * projMatrix B) x y = if x ∈ B ∧ y ∈ B then M x y else 0 := by
  rw [projMatrix_eq_diagReal, diagReal_mul_matrix_mul_diagReal_apply]
  by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp [hx, hy]

private lemma diagReal_mul_trace_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → ℝ) (M : Matrix ι ι ℂ) :
    ((diagReal φ * M * diagReal φ).trace).re = ∑ x : ι, (φ x) ^ 2 * (M x x).re := by
  simp only [Matrix.trace, Matrix.diag_apply, diagReal_mul_matrix_mul_diagReal_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Complex.mul_re]
  ring

private lemma projMatrix_mul_trace_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Finset ι) (M : Matrix ι ι ℂ) :
    ((projMatrix B * M).trace).re = ∑ x ∈ B, (M x x).re := by
  simp only [Matrix.trace, Matrix.diag_apply, projMatrix, Matrix.diagonal_mul, Complex.re_sum]
  rw [← Finset.sum_subset (Finset.subset_univ B)]
  · refine Finset.sum_congr rfl fun x hx => by simp [hx]
  · intro x _ hx; simp [hx]

private lemma projMatrix_mul_projMatrix_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Finset ι) (M : Matrix ι ι ℂ) :
    (projMatrix B * M * projMatrix B).trace = (projMatrix B * M).trace := by
  rw [Matrix.trace_mul_cycle, projMatrix_mul_self]

private lemma posSemidef_diagReal_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : ι → ℝ} (hφ : ∀ x, 0 ≤ φ x) : (diagReal φ).PosSemidef := by
  rw [diagReal, Matrix.posSemidef_diagonal_iff]
  intro x
  exact Complex.le_def.mpr ⟨by simpa using hφ x, by simp⟩

private lemma posSemidef_smul_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℝ} (hr : 0 ≤ r) {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    ((r : ℂ) • A).PosSemidef := by
  have hEq : (r : ℂ) • A =
      diagReal (fun _ => Real.sqrt r) * A * (diagReal (fun _ => Real.sqrt r))ᴴ := by
    rw [diagReal_conjTranspose]
    ext x y
    rw [diagReal_mul_matrix_mul_diagReal_apply, Matrix.smul_apply, smul_eq_mul]
    have hsq : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hr
    calc (r : ℂ) * A x y = (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) * A x y := by rw [hsq]
      _ = (Real.sqrt r : ℂ) * A x y * (Real.sqrt r : ℂ) := by ring
  rw [hEq]
  exact hA.mul_mul_conjTranspose_same _

private lemma posSemidef_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (M : κ → Matrix ι ι ℂ) (hM : ∀ i ∈ s, (M i).PosSemidef) :
    (∑ i ∈ s, M i).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hM a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hM i (Finset.mem_insert_of_mem hi))

private lemma isOneParticleDM_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsOneParticleDM (0 : Matrix ι ι ℂ) :=
  ⟨Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one⟩

private lemma isOneParticleDM_diag_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (φ : κ → ι → ℝ) (Γ : κ → Matrix ι ι ℂ)
    (hsum : ∀ x : ι, ∑ i ∈ s, (φ i x) ^ 2 ≤ 1)
    (hΓ : ∀ i ∈ s, IsOneParticleDM (Γ i)) :
    IsOneParticleDM (∑ i ∈ s, diagReal (φ i) * Γ i * diagReal (φ i)) := by
  constructor
  · refine posSemidef_sum s _ fun i hi => ?_
    simpa [diagReal_conjTranspose] using (hΓ i hi).1.mul_mul_conjTranspose_same (diagReal (φ i))
  · have hEq : (1 : Matrix ι ι ℂ) - ∑ i ∈ s, diagReal (φ i) * Γ i * diagReal (φ i) =
        diagReal (fun x => 1 - ∑ i ∈ s, (φ i x) ^ 2) +
          ∑ i ∈ s, diagReal (φ i) * (1 - Γ i) * diagReal (φ i) := by
      ext x y
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
        diagReal_mul_matrix_mul_diagReal_apply, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy
        simp only [diagReal, Matrix.diagonal_apply_eq, ↓reduceIte, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_sum, Complex.ofReal_pow, mul_sub, sub_mul, mul_one, Finset.sum_sub_distrib]
        have hsq : ∑ i ∈ s, (φ i x : ℂ) * (φ i x : ℂ) = ∑ i ∈ s, (φ i x : ℂ) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsq]; ring
      · simp only [diagReal, Matrix.diagonal_apply_ne _ hxy, hxy, ↓reduceIte, zero_sub, zero_add,
          mul_neg, neg_mul, Finset.sum_neg_distrib]
    rw [hEq]
    refine (posSemidef_diagReal_of_nonneg fun x => sub_nonneg.mpr (hsum x)).add ?_
    refine posSemidef_sum s _ fun i hi => ?_
    simpa [diagReal_conjTranspose] using (hΓ i hi).2.mul_mul_conjTranspose_same (diagReal (φ i))

private lemma isOneParticleDM_proj_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Finset ι) {Γ : Matrix ι ι ℂ} (hΓ : IsOneParticleDM Γ) :
    IsOneParticleDM (projMatrix B * Γ * projMatrix B) := by
  have h := isOneParticleDM_diag_sum ({()} : Finset Unit)
    (fun _ x => if x ∈ B then (1 : ℝ) else 0) (fun _ => Γ)
    (fun x => by by_cases hx : x ∈ B <;> simp [hx]) (fun _ _ => hΓ)
  simpa [projMatrix_eq_diagReal] using h

private lemma isOneParticleDM_convex_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (p : κ → ℝ) (Γ : κ → Matrix ι ι ℂ)
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i ≤ 1)
    (hΓ : ∀ i ∈ s, IsOneParticleDM (Γ i)) :
    IsOneParticleDM (∑ i ∈ s, (p i : ℂ) • Γ i) := by
  have h := isOneParticleDM_diag_sum s (fun i _ => Real.sqrt (p i)) Γ
    (fun _ => by
      calc ∑ i ∈ s, (Real.sqrt (p i)) ^ 2 = ∑ i ∈ s, p i :=
            Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hp0 i hi)
        _ ≤ 1 := hp1) hΓ
  have hEq : ∑ i ∈ s, diagReal (fun _ => Real.sqrt (p i)) * Γ i *
      diagReal (fun _ => Real.sqrt (p i)) = ∑ i ∈ s, (p i : ℂ) • Γ i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    ext x y
    rw [diagReal_mul_matrix_mul_diagReal_apply, Matrix.smul_apply, smul_eq_mul]
    have hsq : (Real.sqrt (p i) : ℂ) * (Real.sqrt (p i) : ℂ) = (p i : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hp0 i hi)
    calc (Real.sqrt (p i) : ℂ) * Γ i x y * (Real.sqrt (p i) : ℂ)
        = (Real.sqrt (p i) : ℂ) * (Real.sqrt (p i) : ℂ) * Γ i x y := by ring
      _ = (p i : ℂ) * Γ i x y := by rw [hsq]
  rwa [hEq] at h

private lemma posSemidef_quad_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (v : ι → ℂ) :
    0 ≤ (star v ⬝ᵥ A *ᵥ v).re :=
  hA.re_dotProduct_nonneg v

private lemma posSemidef_diag_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (x : ι) :
    0 ≤ (A x x).re := by
  have h := posSemidef_quad_re_nonneg hA (Pi.single x (1 : ℂ))
  have hEq : star (Pi.single x (1 : ℂ)) ⬝ᵥ A *ᵥ Pi.single x (1 : ℂ) = A x x := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rwa [hEq] at h

private lemma isOneParticleDM_diag_re_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℂ} (hΓ : IsOneParticleDM Γ) (x : ι) :
    (Γ x x).re ≤ 1 := by
  have h := posSemidef_diag_re_nonneg hΓ.2 x
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h
  linarith

private lemma posSemidef_two_mul_re_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (x y : ι) {a : ℝ} (ha : 0 < a) :
    2 * (A x y).re ≤ a * (A x x).re + a⁻¹ * (A y y).re := by
  by_cases hxy : x = y
  · subst hxy
    have hdiag := posSemidef_diag_re_nonneg hA x
    have h2 : (2 : ℝ) ≤ a + a⁻¹ := by
      have hsq : 0 ≤ (a - 1) ^ 2 := sq_nonneg _
      have hdiv : 0 ≤ (a - 1) ^ 2 / a := div_nonneg hsq ha.le
      have : (a - 1) ^ 2 / a = a + a⁻¹ - 2 := by field_simp; ring
      linarith
    nlinarith
  · let sa : ℝ := Real.sqrt a
    let sb : ℝ := Real.sqrt a⁻¹
    let v : ι → ℂ := Pi.single x (sa : ℂ) - Pi.single y (sb : ℂ)
    have hv := posSemidef_quad_re_nonneg hA v
    have hEq : star v ⬝ᵥ A *ᵥ v =
        (sa : ℂ) * (sa : ℂ) * A x x + (sb : ℂ) * (sb : ℂ) * A y y -
          (sa : ℂ) * (sb : ℂ) * (A x y + A y x) := by
      simp only [v, dotProduct, Matrix.mulVec, Pi.sub_apply, Pi.star_apply, star_sub,
        Pi.single_apply]
      have hsum : ∀ z : ι,
          ∑ w : ι, A z w * ((if w = x then (sa : ℂ) else 0) - (if w = y then (sb : ℂ) else 0)) =
            A z x * (sa : ℂ) - A z y * (sb : ℂ) := by
        intro z
        simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      simp_rw [hsum]
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, apply_ite star, star_zero,
        Complex.star_def, Complex.conj_ofReal, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hEq] at hv
    have hsa : sa * sa = a := Real.mul_self_sqrt ha.le
    have hsb : sb * sb = a⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr ha.le)
    have hsab : sa * sb = 1 := by
      rw [← Real.sqrt_mul ha.le, mul_inv_cancel₀ ha.ne', Real.sqrt_one]
    have hHerm : A y x = star (A x y) := by
      have := congr_fun (congr_fun hA.1 y) x
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hre_add : (A x y + A y x).re = 2 * (A x y).re := by
      rw [hHerm, Complex.add_re, Complex.star_def, Complex.conj_re]; ring
    have hre : ((sa : ℂ) * (sa : ℂ) * A x x + (sb : ℂ) * (sb : ℂ) * A y y -
        (sa : ℂ) * (sb : ℂ) * (A x y + A y x)).re =
        a * (A x x).re + a⁻¹ * (A y y).re - 2 * (A x y).re := by
      have h1 : ((sa : ℂ) * (sa : ℂ) * A x x).re = a * (A x x).re := by
        have : (sa : ℂ) * (sa : ℂ) = (a : ℂ) := by exact_mod_cast hsa
        rw [this]; simp [Complex.mul_re]
      have h2 : ((sb : ℂ) * (sb : ℂ) * A y y).re = a⁻¹ * (A y y).re := by
        have : (sb : ℂ) * (sb : ℂ) = (a⁻¹ : ℂ) := by exact_mod_cast hsb
        rw [this]; simp [Complex.mul_re]
      have h3 : ((sa : ℂ) * (sb : ℂ) * (A x y + A y x)).re = 2 * (A x y).re := by
        have : (sa : ℂ) * (sb : ℂ) = 1 := by exact_mod_cast hsab
        rw [this, one_mul, hre_add]
      rw [Complex.sub_re, Complex.add_re, h1, h2, h3]
    linarith

private lemma elecEnergy_zero {d L : ℕ} [NeZero L] (U : Repulsion) (μ : ℝ)
    (W : Finset (Torus d L)) :
    elecEnergy U μ W 0 = 0 := by
  cases U <;> simp [elecEnergy]

private lemma elecEnergy_add {d L : ℕ} [NeZero L] (U : Repulsion) (μ : ℝ)
    (W : Finset (Torus d L)) (Γ₁ Γ₂ : Matrix (Torus d L) (Torus d L) ℂ) :
    elecEnergy U μ W (Γ₁ + Γ₂) = elecEnergy U μ W Γ₁ + elecEnergy U μ W Γ₂ := by
  cases U <;> simp [elecEnergy, mul_add, Matrix.trace_add, Finset.sum_add_distrib] <;> ring

private lemma elecEnergy_smul {d L : ℕ} [NeZero L] (U : Repulsion) (μ : ℝ)
    (W : Finset (Torus d L)) (r : ℝ) (Γ : Matrix (Torus d L) (Torus d L) ℂ) :
    elecEnergy U μ W ((r : ℂ) • Γ) = r * elecEnergy U μ W Γ := by
  cases U with
  | finite u =>
    simp only [elecEnergy, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Matrix.smul_apply, mul_add,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => by ring
  | infinite =>
    simp [elecEnergy, Matrix.mul_smul, Matrix.trace_smul]

private lemma elecEnergy_sum {d L : ℕ} [NeZero L] {κ : Type*} (U : Repulsion) (μ : ℝ)
    (W : Finset (Torus d L)) (s : Finset κ) (Γ : κ → Matrix (Torus d L) (Torus d L) ℂ) :
    elecEnergy U μ W (∑ i ∈ s, Γ i) = ∑ i ∈ s, elecEnergy U μ W (Γ i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [elecEnergy_zero]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, elecEnergy_add, ih, Finset.sum_insert ha]

/-! ### 1b. Operator Binary Entropy Leaf Lemmas -/

private lemma binEnt_zero : binEnt 0 = 0 := by
  simp [binEnt]

private lemma binEnt_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ binEnt u := by
  unfold binEnt
  have h1 : u * Real.log u ≤ 0 := by
    rcases eq_or_lt_of_le hu0 with rfl | hpos
    · simp
    · exact mul_nonpos_of_nonneg_of_nonpos hu0 (Real.log_nonpos hu0 hu1)
  have h2 : (1 - u) * Real.log (1 - u) ≤ 0 := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hu1) with h0 | hpos
    · rw [← h0]; simp
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos (by linarith) (by linarith))
  linarith

private lemma binEnt_le_log_two {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : binEnt u ≤ Real.log 2 := by
  rcases eq_or_lt_of_le hu0 with rfl | hpos
  · simp [binEnt]; exact Real.log_nonneg (by norm_num)
  rcases eq_or_lt_of_le hu1 with rfl | hlt1
  · simp [binEnt]; exact Real.log_nonneg (by norm_num)
  have h1m : 0 < 1 - u := by linarith
  have hl1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hpos)
  have hl2 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) h1m)
  rw [Real.log_div (by norm_num) hpos.ne', one_div, Real.log_inv] at hl1
  rw [Real.log_div (by norm_num) h1m.ne', one_div, Real.log_inv] at hl2
  have hm1 := mul_le_mul_of_nonneg_left hl1 hpos.le
  have hm2 := mul_le_mul_of_nonneg_left hl2 h1m.le
  have hs1 : u * (2⁻¹ / u - 1) = 1 / 2 - u := by field_simp [hpos.ne']
  have hs2 : (1 - u) * (2⁻¹ / (1 - u) - 1) = 1 / 2 - (1 - u) := by field_simp [h1m.ne']
  rw [hs1] at hm1
  rw [hs2] at hm2
  unfold binEnt
  linarith

private lemma cfc_eq_unitary_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A U : Matrix ι ι ℂ} (hA : A.IsHermitian) (d : ι → ℝ)
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hdiag : A = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) (f : ℝ → ℝ) :
    cfc f A = U * Matrix.diagonal (fun i => (f (d i) : ℂ)) * Uᴴ := by
  rw [hA.cfc_eq]
  change (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun j => (f (hA.eigenvalues j) : ℂ)) *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ =
    U * Matrix.diagonal (fun i => (f (d i) : ℂ)) * Uᴴ
  set V : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hV1 : Vᴴ * V = 1 := by
    have h := hA.eigenvectorUnitary.2.1
    simpa [V, Matrix.star_eq_conjTranspose] using h
  have hV2 : V * Vᴴ = 1 := by
    have h := hA.eigenvectorUnitary.2.2
    simpa [V, Matrix.star_eq_conjTranspose] using h
  have hspec : A = V * Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) * Vᴴ := by
    have h := hA.spectral_theorem
    simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using h
  set W : Matrix ι ι ℂ := Uᴴ * V
  have hcomm : Matrix.diagonal (fun i => (d i : ℂ)) * W =
      W * Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) := by
    calc Matrix.diagonal (fun i => (d i : ℂ)) * W
        = (Uᴴ * U) * Matrix.diagonal (fun i => (d i : ℂ)) * (Uᴴ * V) := by
          rw [hU1, Matrix.one_mul]
      _ = Uᴴ * (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) * V := by
          simp only [Matrix.mul_assoc]
      _ = Uᴴ * A * V := by rw [← hdiag]
      _ = Uᴴ * (V * Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) * Vᴴ) * V := by
          conv_lhs => rw [hspec]
      _ = W * Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) * (Vᴴ * V) := by
          simp only [W, Matrix.mul_assoc]
      _ = W * Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) := by
          rw [hV1, Matrix.mul_one]
  have hfcomm : Matrix.diagonal (fun i => (f (d i) : ℂ)) * W =
      W * Matrix.diagonal (fun j => (f (hA.eigenvalues j) : ℂ)) := by
    ext i j
    have hij := congr_fun (congr_fun hcomm i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases hW : W i j = 0
    · simp [hW]
    · have hEqC : (d i : ℂ) = (hA.eigenvalues j : ℂ) := by
        apply mul_right_cancel₀ hW
        rw [hij, mul_comm]
      have hEq : d i = hA.eigenvalues j := Complex.ofReal_injective hEqC
      rw [hEq, mul_comm]
  calc V * Matrix.diagonal (fun j => (f (hA.eigenvalues j) : ℂ)) * Vᴴ
      = (U * Uᴴ) * V * Matrix.diagonal (fun j => (f (hA.eigenvalues j) : ℂ)) * Vᴴ := by
        rw [hU2, Matrix.one_mul]
    _ = U * (W * Matrix.diagonal (fun j => (f (hA.eigenvalues j) : ℂ))) * Vᴴ := by
        simp only [W, Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => (f (d i) : ℂ)) * W) * Vᴴ := by
        rw [hfcomm]
    _ = U * Matrix.diagonal (fun i => (f (d i) : ℂ)) * (Uᴴ * (V * Vᴴ)) := by
        simp only [W, Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => (f (d i) : ℂ)) * Uᴴ := by
        rw [hV2, Matrix.mul_one]

private lemma opBinEnt_zero_eq {d L : ℕ} [NeZero L] :
    opBinEnt (0 : Matrix (Torus d L) (Torus d L) ℂ) = 0 := by
  unfold opBinEnt
  have h0 : (0 : Matrix (Torus d L) (Torus d L) ℂ) =
      (1 : Matrix (Torus d L) (Torus d L) ℂ) *
      Matrix.diagonal (fun _ => ((0 : ℝ) : ℂ)) *
      (1 : Matrix (Torus d L) (Torus d L) ℂ)ᴴ := by simp
  rw [cfc_eq_unitary_diagonal Matrix.isHermitian_zero (fun _ => 0) (by simp) (by simp) h0 binEnt]
  simp [binEnt_zero]

private lemma trBinEnt_zero {d L : ℕ} [NeZero L] :
    trBinEnt (0 : Matrix (Torus d L) (Torus d L) ℂ) = 0 := by
  simp [trBinEnt, opBinEnt_zero_eq]

private def translateMatrix {d L : ℕ} (t : Torus d L)
    (M : Matrix (Torus d L) (Torus d L) ℂ) : Matrix (Torus d L) (Torus d L) ℂ :=
  fun x y => M (x - t) (y - t)

private def shiftUnitary {d L : ℕ} (t : Torus d L) : Matrix (Torus d L) (Torus d L) ℂ :=
  fun x y => if x - t = y then 1 else 0

private lemma shiftUnitary_mul_conjTranspose {d L : ℕ} [NeZero L] (t : Torus d L) :
    shiftUnitary t * (shiftUnitary t)ᴴ = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, shiftUnitary, Matrix.one_apply]
  have h : ∀ z : Torus d L, (if x - t = z then (1 : ℂ) else 0) *
      star (if y - t = z then (1 : ℂ) else 0) = if z = x - t then (if y - t = x - t then 1 else 0) else 0 := by
    intro z
    by_cases h1 : z = x - t
    · subst h1; by_cases h2 : y - t = x - t <;> simp [h2]
    · have h1' : ¬ (x - t = z) := Ne.symm h1
      simp [h1, h1']
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hxy' : ¬ (y - t = x - t) := fun h => hxy (sub_left_inj.mp h).symm
    simp [hxy, hxy']

private lemma conjTranspose_mul_shiftUnitary {d L : ℕ} [NeZero L] (t : Torus d L) :
    (shiftUnitary t)ᴴ * shiftUnitary t = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, shiftUnitary, Matrix.one_apply]
  have h : ∀ z : Torus d L, star (if z - t = x then (1 : ℂ) else 0) *
      (if z - t = y then (1 : ℂ) else 0) = if z = x + t then (if x = y then 1 else 0) else 0 := by
    intro z
    by_cases h1 : z = x + t
    · subst h1; by_cases h2 : x = y <;> simp [h2]
    · have h1' : ¬ (z - t = x) := fun h => h1 (by rw [← h, sub_add_cancel])
      simp [h1, h1']
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma translateMatrix_eq_conj {d L : ℕ} [NeZero L] (t : Torus d L)
    (M : Matrix (Torus d L) (Torus d L) ℂ) :
    translateMatrix t M = shiftUnitary t * M * (shiftUnitary t)ᴴ := by
  ext x y
  simp only [translateMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, shiftUnitary]
  have h1 : ∀ z : Torus d L,
      (∑ w : Torus d L, (if x - t = w then (1 : ℂ) else 0) * M w z) = M (x - t) z := by
    intro z
    have : ∀ w : Torus d L, (if x - t = w then (1 : ℂ) else 0) * M w z =
        if w = x - t then M w z else 0 := by
      intro w; by_cases hw : w = x - t <;> simp [hw, eq_comm]
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [h1]
  have h2 : ∀ z : Torus d L,
      M (x - t) z * star (if y - t = z then (1 : ℂ) else 0) =
        if z = y - t then M (x - t) z else 0 := by
    intro z; by_cases hz : z = y - t <;> simp [hz, eq_comm]
  simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma opBinEnt_translateMatrix {d L : ℕ} [NeZero L]
    (t : Torus d L) (Γ : Matrix (Torus d L) (Torus d L) ℂ) :
    opBinEnt (translateMatrix t Γ) = translateMatrix t (opBinEnt Γ) := by
  have hHerm_iff : (translateMatrix t Γ).IsHermitian ↔ Γ.IsHermitian := by
    constructor
    · intro h
      ext x y
      have := congr_fun (congr_fun h (x + t)) (y + t)
      simpa [translateMatrix, Matrix.conjTranspose_apply] using this
    · intro h
      ext x y
      simpa [translateMatrix, Matrix.conjTranspose_apply] using congr_fun (congr_fun h (x - t)) (y - t)
  by_cases hΓ : Γ.IsHermitian
  · have hΓt : (translateMatrix t Γ).IsHermitian := hHerm_iff.mpr hΓ
    set V : Matrix (Torus d L) (Torus d L) ℂ := (hΓ.eigenvectorUnitary : Matrix (Torus d L) (Torus d L) ℂ)
    have hV1 : Vᴴ * V = 1 := by simpa [V, Matrix.star_eq_conjTranspose] using hΓ.eigenvectorUnitary.2.1
    have hV2 : V * Vᴴ = 1 := by simpa [V, Matrix.star_eq_conjTranspose] using hΓ.eigenvectorUnitary.2.2
    have hspec : Γ = V * Matrix.diagonal (fun j => (hΓ.eigenvalues j : ℂ)) * Vᴴ := by
      simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hΓ.spectral_theorem
    set P : Matrix (Torus d L) (Torus d L) ℂ := shiftUnitary t
    have hP1 : Pᴴ * P = 1 := conjTranspose_mul_shiftUnitary t
    have hP2 : P * Pᴴ = 1 := shiftUnitary_mul_conjTranspose t
    have hPV1 : (P * V)ᴴ * (P * V) = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ P, hP1,
        Matrix.one_mul, hV1]
    have hPV2 : (P * V) * (P * V)ᴴ = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ, hV2,
        Matrix.one_mul, hP2]
    have hspec_t : translateMatrix t Γ =
        (P * V) * Matrix.diagonal (fun j => (hΓ.eigenvalues j : ℂ)) * (P * V)ᴴ := by
      rw [translateMatrix_eq_conj, Matrix.conjTranspose_mul]
      conv_lhs => rw [hspec]
      simp only [P, Matrix.mul_assoc]
    unfold opBinEnt
    rw [cfc_eq_unitary_diagonal hΓt hΓ.eigenvalues hPV1 hPV2 hspec_t binEnt,
      cfc_eq_unitary_diagonal hΓ hΓ.eigenvalues hV1 hV2 hspec binEnt,
      translateMatrix_eq_conj, Matrix.conjTranspose_mul]
    simp only [P, Matrix.mul_assoc]
  · have hΓt : ¬ (translateMatrix t Γ).IsHermitian := fun h => hΓ (hHerm_iff.mp h)
    have hsa1 : ¬ IsSelfAdjoint Γ := by
      simpa [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.IsHermitian] using hΓ
    have hsa2 : ¬ IsSelfAdjoint (translateMatrix t Γ) := by
      simpa [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.IsHermitian] using hΓt
    unfold opBinEnt
    rw [cfc_apply_of_not_predicate (translateMatrix t Γ) hsa2,
      cfc_apply_of_not_predicate Γ hsa1]
    ext x y; rfl

private lemma opBinEnt_diag_bounds {d L : ℕ} [NeZero L]
    {Γ : Matrix (Torus d L) (Torus d L) ℂ} (hΓ : IsOneParticleDM Γ) (x : Torus d L) :
    0 ≤ (opBinEnt Γ x x).re ∧ (opBinEnt Γ x x).re ≤ Real.log 2 := by
  have hHerm : Γ.IsHermitian := hΓ.1.isHermitian
  set V : Matrix (Torus d L) (Torus d L) ℂ := (hHerm.eigenvectorUnitary : Matrix (Torus d L) (Torus d L) ℂ)
  have hV1 : Vᴴ * V = 1 := by simpa [V, Matrix.star_eq_conjTranspose] using hHerm.eigenvectorUnitary.2.1
  have hV2 : V * Vᴴ = 1 := by simpa [V, Matrix.star_eq_conjTranspose] using hHerm.eigenvectorUnitary.2.2
  have hspec : Γ = V * Matrix.diagonal (fun j => (hHerm.eigenvalues j : ℂ)) * Vᴴ := by
    simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hHerm.spectral_theorem
  have heig : ∀ j, 0 ≤ hHerm.eigenvalues j ∧ hHerm.eigenvalues j ≤ 1 := by
    intro j
    have hD1 : (Matrix.diagonal (fun k => (hHerm.eigenvalues k : ℂ))).PosSemidef := by
      have h := hΓ.1.conjTranspose_mul_mul_same V
      have heq : Vᴴ * Γ * V = Matrix.diagonal (fun k => (hHerm.eigenvalues k : ℂ)) := by
        calc Vᴴ * Γ * V = Vᴴ * (V * Matrix.diagonal (fun k => (hHerm.eigenvalues k : ℂ)) * Vᴴ) * V := by
              conv_lhs => rw [hspec]
          _ = (Vᴴ * V) * Matrix.diagonal (fun k => (hHerm.eigenvalues k : ℂ)) * (Vᴴ * V) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun k => (hHerm.eigenvalues k : ℂ)) := by
              rw [hV1, Matrix.one_mul, Matrix.mul_one]
      rwa [heq] at h
    have hD2 : (Matrix.diagonal (fun k => ((1 - hHerm.eigenvalues k : ℝ) : ℂ))).PosSemidef := by
      have h := hΓ.2.conjTranspose_mul_mul_same V
      have heq : Vᴴ * (1 - Γ) * V = Matrix.diagonal (fun k => ((1 - hHerm.eigenvalues k : ℝ) : ℂ)) := by
        calc Vᴴ * (1 - Γ) * V = Vᴴ * V - Vᴴ * Γ * V := by
              rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
          _ = 1 - Matrix.diagonal (fun k => (hHerm.eigenvalues k : ℂ)) := by
              rw [hV1]
              congr 1
              calc Vᴴ * Γ * V = Vᴴ * (V * Matrix.diagonal (fun k => (hHerm.eigenvalues k : ℂ)) * Vᴴ) * V := by
                    conv_lhs => rw [hspec]
                _ = (Vᴴ * V) * Matrix.diagonal (fun k => (hHerm.eigenvalues k : ℂ)) * (Vᴴ * V) := by
                    simp only [Matrix.mul_assoc]
                _ = Matrix.diagonal (fun k => (hHerm.eigenvalues k : ℂ)) := by
                    rw [hV1, Matrix.one_mul, Matrix.mul_one]
          _ = Matrix.diagonal (fun k => ((1 - hHerm.eigenvalues k : ℝ) : ℂ)) := by
              ext a b; by_cases hab : a = b <;> simp [hab]
      rwa [heq] at h
    have h0 := posSemidef_diag_re_nonneg hD1 j
    have h1 := posSemidef_diag_re_nonneg hD2 j
    simp only [Matrix.diagonal_apply_eq, Complex.ofReal_re] at h0 h1
    exact ⟨h0, by linarith⟩
  have hop : opBinEnt Γ = V * Matrix.diagonal (fun j => (binEnt (hHerm.eigenvalues j) : ℂ)) * Vᴴ :=
    cfc_eq_unitary_diagonal hHerm hHerm.eigenvalues hV1 hV2 hspec binEnt
  have hdiag : (opBinEnt Γ x x).re = ∑ j, Complex.normSq (V x j) * binEnt (hHerm.eigenvalues j) := by
    rw [hop, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hns : V x j * star (V x j) = (Complex.normSq (V x j) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    calc (V x j * (binEnt (hHerm.eigenvalues j) : ℂ) * star (V x j)).re
        = ((V x j * star (V x j)) * (binEnt (hHerm.eigenvalues j) : ℂ)).re := by ring_nf
      _ = ((Complex.normSq (V x j) : ℂ) * (binEnt (hHerm.eigenvalues j) : ℂ)).re := by rw [hns]
      _ = Complex.normSq (V x j) * binEnt (hHerm.eigenvalues j) := by simp
  have hsum1 : ∑ j, Complex.normSq (V x j) = 1 := by
    have hxx := congr_arg Complex.re (congr_fun (congr_fun hV2 x) x)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.re_sum] at hxx
    rw [← hxx]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [hdiag]
  constructor
  · exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (Complex.normSq_nonneg _) (binEnt_nonneg (heig j).1 (heig j).2)
  · calc ∑ j, Complex.normSq (V x j) * binEnt (hHerm.eigenvalues j)
        ≤ ∑ j, Complex.normSq (V x j) * Real.log 2 :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (binEnt_le_log_two (heig j).1 (heig j).2) (Complex.normSq_nonneg _)
      _ = (∑ j, Complex.normSq (V x j)) * Real.log 2 := (Finset.sum_mul ..).symm
      _ = Real.log 2 := by rw [hsum1, one_mul]

private lemma opBinEnt_proj_diag_zero {d L : ℕ} [NeZero L]
    (B : Finset (Torus d L)) {Γ : Matrix (Torus d L) (Torus d L) ℂ} (hΓ : IsOneParticleDM Γ)
    {x : Torus d L} (hx : x ∉ B) :
    (opBinEnt (projMatrix B * Γ * projMatrix B) x x).re = 0 := by
  set A := projMatrix B * Γ * projMatrix B
  have hA : A.IsHermitian := (isOneParticleDM_proj_mul B hΓ).1.isHermitian
  set V : Matrix (Torus d L) (Torus d L) ℂ := (hA.eigenvectorUnitary : Matrix (Torus d L) (Torus d L) ℂ)
  have hV1 : Vᴴ * V = 1 := by simpa [V, Matrix.star_eq_conjTranspose] using hA.eigenvectorUnitary.2.1
  have hV2 : V * Vᴴ = 1 := by simpa [V, Matrix.star_eq_conjTranspose] using hA.eigenvectorUnitary.2.2
  have hspec : A = V * Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) * Vᴴ := by
    simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hA.spectral_theorem
  have hAV : A * V = V * Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) := by
    calc A * V = V * Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) * (Vᴴ * V) := by
          conv_lhs => rw [hspec]
          simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) := by rw [hV1, Matrix.mul_one]
  have hrow0 : ∀ y, A x y = 0 := fun y => by
    simp [A, projMatrix_mul_matrix_mul_projMatrix_apply, hx]
  have hop : opBinEnt A = V * Matrix.diagonal (fun j => (binEnt (hA.eigenvalues j) : ℂ)) * Vᴴ :=
    cfc_eq_unitary_diagonal hA hA.eigenvalues hV1 hV2 hspec binEnt
  rw [hop, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hxj := congr_fun (congr_fun hAV x) j
  rw [Matrix.mul_apply, Matrix.mul_diagonal] at hxj
  simp only [hrow0, zero_mul, Finset.sum_const_zero] at hxj
  rcases mul_eq_zero.mp hxj.symm with hVxj | heig0
  · simp [hVxj]
  · have h0 : hA.eigenvalues j = 0 := Complex.ofReal_eq_zero.mp heig0
    simp [h0, binEnt_zero]

/-! ### 1c. Polymorphic Trace Jensen, Classical Shannon Entropy, Mixtures, and Translates -/

private lemma opBinEnt_trace_jensen_fintype {d L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (hEnt : MatrixEntropyInput d) {ι : Type*} [Fintype ι]
    (φ : ι → Torus d L → ℝ) (Γ : ι → Matrix (Torus d L) (Torus d L) ℂ)
    (hsum : ∀ x : Torus d L, ∑ i : ι, (φ i x) ^ 2 = 1)
    (hΓ : ∀ i : ι, IsOneParticleDM (Γ i)) :
    ∑ i : ι, ((diagReal (φ i) * opBinEnt (Γ i) * diagReal (φ i)).trace).re ≤
      trBinEnt (∑ i : ι, diagReal (φ i) * Γ i * diagReal (φ i)) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hsum' : ∀ x : Torus d L, ∑ j : Fin (Fintype.card ι), (φ (e.symm j) x) ^ 2 = 1 := by
    intro x
    rw [Equiv.sum_comp e.symm (fun i => (φ i x) ^ 2)]
    exact hsum x
  have h := hEnt.opBinEnt_trace_jensen L hL (Fintype.card ι)
    (fun j => φ (e.symm j)) (fun j => Γ (e.symm j)) hsum' (fun j => hΓ (e.symm j))
  rw [Equiv.sum_comp e.symm (fun i => ((diagReal (φ i) * opBinEnt (Γ i) * diagReal (φ i)).trace).re),
    Equiv.sum_comp e.symm (fun i => diagReal (φ i) * Γ i * diagReal (φ i))] at h
  exact h

private lemma trBinEnt_convex_sum {d L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (hEnt : MatrixEntropyInput d) {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (Γ : ι → Matrix (Torus d L) (Torus d L) ℂ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hΓ : ∀ i, IsOneParticleDM (Γ i)) :
    ∑ i, p i * trBinEnt (Γ i) ≤ trBinEnt (∑ i, (p i : ℂ) • Γ i) := by
  have hsum : ∀ x : Torus d L, ∑ i : ι, (Real.sqrt (p i)) ^ 2 = 1 := by
    intro _
    calc ∑ i : ι, (Real.sqrt (p i)) ^ 2 = ∑ i : ι, p i :=
          Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hp0 i)
      _ = 1 := hp1
  have h := opBinEnt_trace_jensen_fintype hL hEnt (fun i _ => Real.sqrt (p i)) Γ hsum hΓ
  have hLhs : ∑ i : ι, ((diagReal (fun _ => Real.sqrt (p i)) * opBinEnt (Γ i) *
      diagReal (fun _ => Real.sqrt (p i))).trace).re = ∑ i : ι, p i * trBinEnt (Γ i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diagReal_mul_trace_re, trBinEnt, Matrix.trace, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Real.sq_sqrt (hp0 i)]; rfl
  have hRhs : ∑ i : ι, diagReal (fun _ => Real.sqrt (p i)) * Γ i *
      diagReal (fun _ => Real.sqrt (p i)) = ∑ i : ι, (p i : ℂ) • Γ i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ext x y
    rw [diagReal_mul_matrix_mul_diagReal_apply, Matrix.smul_apply, smul_eq_mul]
    have hsq : (Real.sqrt (p i) : ℂ) * (Real.sqrt (p i) : ℂ) = (p i : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hp0 i)
    calc (Real.sqrt (p i) : ℂ) * Γ i x y * (Real.sqrt (p i) : ℂ)
        = (Real.sqrt (p i) : ℂ) * (Real.sqrt (p i) : ℂ) * Γ i x y := by ring
      _ = (p i : ℂ) * Γ i x y := by rw [hsq]
  rw [hLhs, hRhs] at h
  exact h

private lemma shannonEnt_convex_mixture {α ι : Type*} [Fintype α] [Fintype ι]
    (p : ι → ℝ) (P : ι → α → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hP0 : ∀ i x, 0 ≤ P i x) (hP1 : ∀ i, ∑ x, P i x = 1) :
    ∑ i, p i * shannonEnt (P i) ≤ shannonEnt (fun x => ∑ i, p i * P i x) := by
  let Q : α → ℝ := fun x => ∑ i, p i * P i x
  have hQ0 : ∀ x, 0 ≤ Q x := fun x => Finset.sum_nonneg fun i _ => mul_nonneg (hp0 i) (hP0 i x)
  have hQ1 : ∑ x, Q x = 1 := by
    simp only [Q]
    rw [Finset.sum_comm]
    calc ∑ i, ∑ x, p i * P i x = ∑ i, p i * ∑ x, P i x :=
          Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
      _ = ∑ i, p i * 1 := Finset.sum_congr rfl fun i _ => by rw [hP1 i]
      _ = 1 := by simpa using hp1
  have hterm : ∀ x i,
      p i * P i x * Real.log (Q x) - p i * (P i x * Real.log (P i x)) ≤
        p i * Q x - p i * P i x := by
    intro x i
    by_cases hpi : p i = 0
    · simp [hpi]
    by_cases hPix : P i x = 0
    · simp [hPix, mul_nonneg (hp0 i) (hQ0 x)]
    have hpi_pos : 0 < p i := lt_of_le_of_ne (hp0 i) (Ne.symm hpi)
    have hPix_pos : 0 < P i x := lt_of_le_of_ne (hP0 i x) (Ne.symm hPix)
    have hQx_pos : 0 < Q x := by
      have hle : p i * P i x ≤ Q x :=
        Finset.single_le_sum (fun j _ => mul_nonneg (hp0 j) (hP0 j x)) (Finset.mem_univ i)
      linarith [mul_pos hpi_pos hPix_pos]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hQx_pos hPix_pos)
    rw [Real.log_div hQx_pos.ne' hPix_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (mul_pos hpi_pos hPix_pos).le
    have hrhs : p i * P i x * (Q x / P i x - 1) = p i * Q x - p i * P i x := by
      field_simp [hPix_pos.ne']
    linarith
  have hsum_le : ∑ x, ∑ i, (p i * P i x * Real.log (Q x) - p i * (P i x * Real.log (P i x))) ≤
      ∑ x, ∑ i, (p i * Q x - p i * P i x) :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => hterm x i
  have hRhs : ∑ x, ∑ i, (p i * Q x - p i * P i x) = 0 := by
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
    rw [hQ1]; ring
  have hLhs : ∑ x, ∑ i, (p i * P i x * Real.log (Q x) - p i * (P i x * Real.log (P i x))) =
      -shannonEnt Q + ∑ i, p i * shannonEnt (P i) := by
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, shannonEnt, mul_neg, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    have h2 : ∑ i, ∑ x, p i * (P i x * Real.log (P i x)) =
        ∑ i, p i * ∑ x, P i x * Real.log (P i x) :=
      Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
    rw [h2]; ring
  linarith

private lemma marginalLaw_nonneg {d L : ℕ} [NeZero L]
    (P : Finset (Torus d L) → ℝ) (hP0 : ∀ W, 0 ≤ P W) (Y A : Finset (Torus d L)) :
    0 ≤ marginalLaw P Y A := by
  refine Finset.sum_nonneg fun W _ => ?_
  split_ifs
  · exact hP0 W
  · exact le_rfl

private lemma marginalLaw_sum {d L : ℕ} [NeZero L]
    (P : Finset (Torus d L) → ℝ) (hP1 : ∑ W, P W = 1) (Y : Finset (Torus d L)) :
    ∑ A, marginalLaw P Y A = 1 := by
  simp only [marginalLaw]
  rw [Finset.sum_comm]
  calc ∑ W, ∑ A, (if W ∩ Y = A then P W else 0) = ∑ W, P W := by
        refine Finset.sum_congr rfl fun W _ => ?_
        simp
    _ = 1 := hP1

private lemma marginalLaw_eq_zero_of_not_subset {d L : ℕ} [NeZero L]
    (P : Finset (Torus d L) → ℝ) (Y A : Finset (Torus d L)) (hA : ¬ A ⊆ Y) :
    marginalLaw P Y A = 0 := by
  refine Finset.sum_eq_zero fun W _ => ?_
  split_ifs with h
  · exfalso; exact hA (h ▸ Finset.inter_subset_right)
  · rfl

private lemma marginalLaw_univ {d L : ℕ} [NeZero L]
    (P : Finset (Torus d L) → ℝ) :
    marginalLaw P Finset.univ = P := by
  funext A
  simp [marginalLaw]

private lemma shannonEnt_marginal_empty {d L : ℕ} [NeZero L]
    (P : Finset (Torus d L) → ℝ) (hP1 : ∑ W, P W = 1) :
    shannonEnt (marginalLaw P ∅) = 0 := by
  simp only [shannonEnt]
  have h : ∀ A : Finset (Torus d L),
      marginalLaw P ∅ A * Real.log (marginalLaw P ∅ A) = 0 := by
    intro A
    by_cases hA : A = ∅
    · subst hA
      have h1 : marginalLaw P ∅ ∅ = 1 := by simpa [marginalLaw] using hP1
      simp [h1]
    · have h0 : marginalLaw P ∅ A = 0 := by
        refine Finset.sum_eq_zero fun W _ => ?_
        simp [Ne.symm hA]
      simp [h0]
  simp [h]

private lemma marginalLaw_marginalLaw {d L : ℕ} [NeZero L]
    (P : Finset (Torus d L) → ℝ) (A B : Finset (Torus d L)) :
    marginalLaw (marginalLaw P A) B = marginalLaw P (A ∩ B) := by
  funext S
  simp only [marginalLaw]
  calc ∑ U : Finset (Torus d L), (if U ∩ B = S then ∑ W, if W ∩ A = U then P W else 0 else 0)
      = ∑ U : Finset (Torus d L), ∑ W : Finset (Torus d L),
          if U ∩ B = S ∧ W ∩ A = U then P W else 0 := by
        refine Finset.sum_congr rfl fun U _ => ?_
        by_cases hU : U ∩ B = S <;> simp [hU]
    _ = ∑ W : Finset (Torus d L), ∑ U : Finset (Torus d L),
          if U ∩ B = S ∧ W ∩ A = U then P W else 0 := Finset.sum_comm
    _ = ∑ W : Finset (Torus d L), if W ∩ (A ∩ B) = S then P W else 0 := by
        refine Finset.sum_congr rfl fun W _ => ?_
        have : (∑ U : Finset (Torus d L), if U ∩ B = S ∧ W ∩ A = U then P W else 0) =
            ∑ U : Finset (Torus d L), if U = W ∩ A then (if (W ∩ A) ∩ B = S then P W else 0) else 0 := by
          refine Finset.sum_congr rfl fun U _ => ?_
          by_cases h : U = W ∩ A
          · subst h; simp
          · have h' : ¬ (W ∩ A = U) := Ne.symm h
            simp [h, h']
        rw [this]; simp [Finset.inter_assoc]

private lemma sum_powerset_disjoint_union {α : Type*} [Fintype α] [DecidableEq α]
    {X Y : Finset α} (hdisj : Disjoint X Y) (F : Finset α → ℝ)
    (hF : ∀ W, ¬ W ⊆ X ∪ Y → F W = 0) :
    ∑ W : Finset α, F W = ∑ U ∈ X.powerset, ∑ V ∈ Y.powerset, F (U ∪ V) := by
  have h1 : ∑ W : Finset α, F W = ∑ W ∈ (X ∪ Y).powerset, F W := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    intro W _ hW
    exact hF W (Finset.mem_powerset.not.mp hW)
  rw [h1, ← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp ⊢
    exact Finset.union_subset_union hp.1 hp.2
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_product, Finset.mem_powerset] at hp₁ hp₂
    have hX1 : (p₁.1 ∪ p₁.2) ∩ X = p₁.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp₁.1,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_right hp₁.2).symm, Finset.union_empty]
    have hX2 : (p₂.1 ∪ p₂.2) ∩ X = p₂.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp₂.1,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_right hp₂.2).symm, Finset.union_empty]
    have hY1 : (p₁.1 ∪ p₁.2) ∩ Y = p₁.2 := by
      rw [Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hp₁.1),
        Finset.inter_eq_left.mpr hp₁.2, Finset.empty_union]
    have hY2 : (p₂.1 ∪ p₂.2) ∩ Y = p₂.2 := by
      rw [Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hp₂.1),
        Finset.inter_eq_left.mpr hp₂.2, Finset.empty_union]
    ext
    · rw [← hX1, ← hX2, heq]
    · rw [← hY1, ← hY2, heq]
  · intro W hW
    simp only [Finset.mem_powerset] at hW
    refine ⟨(W ∩ X, W ∩ Y), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_powerset]
      exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
    · rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hW]
  · intro _ _; rfl

private lemma shannonEnt_product_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    {X Y : Finset α} (hdisj : Disjoint X Y)
    (P₁ P₂ : Finset α → ℝ)
    (h1_supp : ∀ U, ¬ U ⊆ X → P₁ U = 0)
    (h2_supp : ∀ V, ¬ V ⊆ Y → P₂ V = 0)
    (h1_sum : ∑ U, P₁ U = 1) (h2_sum : ∑ V, P₂ V = 1) :
    let P : Finset α → ℝ := fun W => if W ⊆ X ∪ Y then P₁ (W ∩ X) * P₂ (W ∩ Y) else 0
    (∑ W, P W = 1) ∧ shannonEnt P = shannonEnt P₁ + shannonEnt P₂ := by
  intro P
  have hP1_pow : ∑ U ∈ X.powerset, P₁ U = 1 := by
    rw [← h1_sum]
    refine Finset.sum_subset (Finset.subset_univ _) fun U _ hU => h1_supp U (by simpa using hU)
  have hP2_pow : ∑ V ∈ Y.powerset, P₂ V = 1 := by
    rw [← h2_sum]
    refine Finset.sum_subset (Finset.subset_univ _) fun V _ hV => h2_supp V (by simpa using hV)
  have hInter : ∀ U ∈ X.powerset, ∀ V ∈ Y.powerset, (U ∪ V) ∩ X = U ∧ (U ∪ V) ∩ Y = V := by
    intro U hU V hV
    simp only [Finset.mem_powerset] at hU hV
    constructor
    · rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hU,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_right hV).symm, Finset.union_empty]
    · rw [Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hU),
        Finset.inter_eq_left.mpr hV, Finset.empty_union]
  constructor
  · rw [sum_powerset_disjoint_union hdisj P (fun W hW => by simp [P, hW])]
    have : ∑ U ∈ X.powerset, ∑ V ∈ Y.powerset, P (U ∪ V) =
        (∑ U ∈ X.powerset, P₁ U) * (∑ V ∈ Y.powerset, P₂ V) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun V hV => ?_
      have hsub : U ∪ V ⊆ X ∪ Y :=
        Finset.union_subset_union (Finset.mem_powerset.mp hU) (Finset.mem_powerset.mp hV)
      have ⟨hIX, hIY⟩ := hInter U hU V hV
      simp [P, hsub, hIX, hIY]
    rw [this, hP1_pow, hP2_pow, mul_one]
  · simp only [shannonEnt]
    rw [sum_powerset_disjoint_union hdisj (fun W => P W * Real.log (P W))
      (fun W hW => by simp [P, hW])]
    have hlog_mul : ∀ U ∈ X.powerset, ∀ V ∈ Y.powerset,
        P (U ∪ V) * Real.log (P (U ∪ V)) =
          (P₁ U * Real.log (P₁ U)) * P₂ V + P₁ U * (P₂ V * Real.log (P₂ V)) := by
      intro U hU V hV
      have hsub : U ∪ V ⊆ X ∪ Y :=
        Finset.union_subset_union (Finset.mem_powerset.mp hU) (Finset.mem_powerset.mp hV)
      have ⟨hIX, hIY⟩ := hInter U hU V hV
      simp only [P, hsub, ↓reduceIte, hIX, hIY]
      by_cases h1 : P₁ U = 0
      · simp [h1]
      by_cases h2 : P₂ V = 0
      · simp [h2]
      rw [Real.log_mul h1 h2]; ring
    have hsum : ∑ U ∈ X.powerset, ∑ V ∈ Y.powerset, P (U ∪ V) * Real.log (P (U ∪ V)) =
        (∑ U ∈ X.powerset, P₁ U * Real.log (P₁ U)) * (∑ V ∈ Y.powerset, P₂ V) +
        (∑ U ∈ X.powerset, P₁ U) * (∑ V ∈ Y.powerset, P₂ V * Real.log (P₂ V)) := by
      calc ∑ U ∈ X.powerset, ∑ V ∈ Y.powerset, P (U ∪ V) * Real.log (P (U ∪ V))
          = ∑ U ∈ X.powerset, ∑ V ∈ Y.powerset,
              ((P₁ U * Real.log (P₁ U)) * P₂ V + P₁ U * (P₂ V * Real.log (P₂ V))) :=
            Finset.sum_congr rfl fun U hU => Finset.sum_congr rfl fun V hV => hlog_mul U hU V hV
        _ = ∑ U ∈ X.powerset, ((P₁ U * Real.log (P₁ U)) * (∑ V ∈ Y.powerset, P₂ V) +
              P₁ U * (∑ V ∈ Y.powerset, P₂ V * Real.log (P₂ V))) := by
            refine Finset.sum_congr rfl fun U _ => ?_
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    rw [hsum, hP1_pow, hP2_pow, mul_one, one_mul]
    have hE1 : ∑ U ∈ X.powerset, P₁ U * Real.log (P₁ U) = ∑ U, P₁ U * Real.log (P₁ U) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun U _ hU => ?_
      simp [h1_supp U (by simpa using hU)]
    have hE2 : ∑ V ∈ Y.powerset, P₂ V * Real.log (P₂ V) = ∑ V, P₂ V * Real.log (P₂ V) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun V _ hV => ?_
      simp [h2_supp V (by simpa using hV)]
    rw [hE1, hE2]; ring

/-- Convex mixture of a finite family of states. -/
private noncomputable def mixState {d L : ℕ} [NeZero L] {U : Repulsion} {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (S : ι → State d L U) :
    State d L U where
  heavyLaw W := ∑ i, p i * (S i).heavyLaw W
  heavyLaw_nonneg W := Finset.sum_nonneg fun i _ => mul_nonneg (hp0 i) ((S i).heavyLaw_nonneg W)
  heavyLaw_sum := by
    rw [Finset.sum_comm]
    calc ∑ i, ∑ W, p i * (S i).heavyLaw W = ∑ i, p i * ∑ W, (S i).heavyLaw W :=
          Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
      _ = ∑ i, p i := Finset.sum_congr rfl fun i _ => by rw [(S i).heavyLaw_sum, mul_one]
      _ = 1 := hp1
  dm W :=
    let P := ∑ i, p i * (S i).heavyLaw W
    if P = 0 then 0
    else ∑ i, ((p i * (S i).heavyLaw W / P : ℝ) : ℂ) • (S i).dm W
  dm_admissible W := by
    dsimp only
    split_ifs with hP
    · exact ⟨isOneParticleDM_zero, fun _ _ _ _ => rfl⟩
    · have hP_pos : 0 < ∑ i, p i * (S i).heavyLaw W :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_nonneg (hp0 i) ((S i).heavyLaw_nonneg W))
          (Ne.symm hP)
      constructor
      · refine isOneParticleDM_convex_sum Finset.univ _ _
          (fun i _ => div_nonneg (mul_nonneg (hp0 i) ((S i).heavyLaw_nonneg W)) hP_pos.le) ?_
          (fun i _ => ((S i).dm_admissible W).1)
        rw [← Finset.sum_div, div_self hP]
      · intro hU x hx y
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [((S i).dm_admissible W).2 hU x hx y, mul_zero]

private lemma heavyDensityFinite_mixState {d L : ℕ} [NeZero L] {U : Repulsion}
    {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (S : ι → State d L U) :
    heavyDensityFinite (mixState p hp0 hp1 S) = ∑ i, p i * heavyDensityFinite (S i) := by
  simp only [heavyDensityFinite, mixState, Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun W _ => by ring

private lemma freeEnergyFunc_mixState_le {d L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (hEnt : MatrixEntropyInput d) {U : Repulsion} {T : ℝ} (hT : 0 < T) (μ μh : ℝ)
    {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (S : ι → State d L U) :
    freeEnergyFunc d L U T μ μh (mixState p hp0 hp1 S) ≤
      ∑ i, p i * freeEnergyFunc d L U T μ μh (S i) := by
  let Ξ := mixState p hp0 hp1 S
  have hShan : ∑ i, p i * shannonEnt (S i).heavyLaw ≤ shannonEnt Ξ.heavyLaw :=
    shannonEnt_convex_mixture p (fun i => (S i).heavyLaw) hp0 hp1
      (fun i => (S i).heavyLaw_nonneg) (fun i => (S i).heavyLaw_sum)
  have hW : ∀ W : Finset (Torus d L),
      Ξ.heavyLaw W * (elecEnergy U μ W (Ξ.dm W) - T * trBinEnt (Ξ.dm W) - μh * (W.card : ℝ)) ≤
        ∑ i, p i * (S i).heavyLaw W *
          (elecEnergy U μ W ((S i).dm W) - T * trBinEnt ((S i).dm W) - μh * (W.card : ℝ)) := by
    intro W
    by_cases hP : Ξ.heavyLaw W = 0
    · have hzero : ∀ i, p i * (S i).heavyLaw W = 0 := by
        have hsum0 : ∑ i, p i * (S i).heavyLaw W = 0 := hP
        intro i
        have := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => mul_nonneg (hp0 j) ((S j).heavyLaw_nonneg W))).mp hsum0 i (Finset.mem_univ i)
        exact this
      simp [hP, hzero]
    · have hP_pos : 0 < Ξ.heavyLaw W := lt_of_le_of_ne (Ξ.heavyLaw_nonneg W) (Ne.symm hP)
      have hP' : ∑ i, p i * (S i).heavyLaw W ≠ 0 := hP
      have hdm : Ξ.dm W =
          ∑ i, ((p i * (S i).heavyLaw W / Ξ.heavyLaw W : ℝ) : ℂ) • (S i).dm W := by
        simp [Ξ, mixState, hP']
      have hElec : Ξ.heavyLaw W * elecEnergy U μ W (Ξ.dm W) =
          ∑ i, p i * (S i).heavyLaw W * elecEnergy U μ W ((S i).dm W) := by
        rw [hdm, elecEnergy_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [elecEnergy_smul]
        field_simp [hP_pos.ne']
      have hEntW : ∑ i, p i * (S i).heavyLaw W * trBinEnt ((S i).dm W) ≤
          Ξ.heavyLaw W * trBinEnt (Ξ.dm W) := by
        have hw0 : ∀ i, 0 ≤ p i * (S i).heavyLaw W / Ξ.heavyLaw W := fun i =>
          div_nonneg (mul_nonneg (hp0 i) ((S i).heavyLaw_nonneg W)) hP_pos.le
        have hw1 : ∑ i, p i * (S i).heavyLaw W / Ξ.heavyLaw W = 1 := by
          rw [← Finset.sum_div]; exact div_self hP
        have hj := trBinEnt_convex_sum hL hEnt _ (fun i => (S i).dm W) hw0 hw1
          (fun i => ((S i).dm_admissible W).1)
        rw [← hdm] at hj
        have hmul := mul_le_mul_of_nonneg_left hj hP_pos.le
        rw [Finset.mul_sum] at hmul
        refine le_trans (le_of_eq ?_) hmul
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp [hP_pos.ne']
      have hHeavy : Ξ.heavyLaw W * (μh * (W.card : ℝ)) =
          ∑ i, p i * (S i).heavyLaw W * (μh * (W.card : ℝ)) := by
        rw [← Finset.sum_mul]; rfl
      have hExp : ∑ i, p i * (S i).heavyLaw W *
            (elecEnergy U μ W ((S i).dm W) - T * trBinEnt ((S i).dm W) - μh * (W.card : ℝ)) =
          (∑ i, p i * (S i).heavyLaw W * elecEnergy U μ W ((S i).dm W)) -
          T * (∑ i, p i * (S i).heavyLaw W * trBinEnt ((S i).dm W)) -
          (∑ i, p i * (S i).heavyLaw W * (μh * (W.card : ℝ))) := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hExp]
      nlinarith
  have hsumW := Finset.sum_le_sum (s := Finset.univ) fun W _ => hW W
  simp only [freeEnergyFunc]
  have hRhs : ∑ i, p i * ((∑ W, (S i).heavyLaw W *
        (elecEnergy U μ W ((S i).dm W) - T * trBinEnt ((S i).dm W) - μh * (W.card : ℝ))) -
        T * shannonEnt (S i).heavyLaw) =
      (∑ W, ∑ i, p i * (S i).heavyLaw W *
        (elecEnergy U μ W ((S i).dm W) - T * trBinEnt ((S i).dm W) - μh * (W.card : ℝ))) -
      T * ∑ i, p i * shannonEnt (S i).heavyLaw := by
    have hsplit : ∑ i, p i * ((∑ W, (S i).heavyLaw W *
          (elecEnergy U μ W ((S i).dm W) - T * trBinEnt ((S i).dm W) - μh * (W.card : ℝ))) -
          T * shannonEnt (S i).heavyLaw) =
        (∑ i, p i * ∑ W, (S i).heavyLaw W *
          (elecEnergy U μ W ((S i).dm W) - T * trBinEnt ((S i).dm W) - μh * (W.card : ℝ))) -
        ∑ i, p i * (T * shannonEnt (S i).heavyLaw) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => mul_sub ..
    rw [hsplit]
    congr 1
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun W _ => Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
  rw [hRhs]
  nlinarith

/-- Translation of a finite-volume state by `t : Torus d L`. -/
private def translateState {d L : ℕ} [NeZero L] {U : Repulsion}
    (Φ : State d L U) (t : Torus d L) : State d L U where
  heavyLaw W := Φ.heavyLaw (W.image (· - t))
  heavyLaw_nonneg W := Φ.heavyLaw_nonneg _
  heavyLaw_sum := by
    let e : Finset (Torus d L) ≃ Finset (Torus d L) :=
      { toFun := fun W => W.image (· - t)
        invFun := fun W => W.image (· + t)
        left_inv := fun W => by ext x; simp [sub_eq_add_neg]
        right_inv := fun W => by ext x; simp [sub_eq_add_neg] }
    exact (Equiv.sum_comp e Φ.heavyLaw).trans Φ.heavyLaw_sum
  dm W := translateMatrix t (Φ.dm (W.image (· - t)))
  dm_admissible W := by
    have hadm := Φ.dm_admissible (W.image (· - t))
    have hPSD : ∀ {M : Matrix (Torus d L) (Torus d L) ℂ},
        M.PosSemidef → (translateMatrix t M).PosSemidef := by
      intro M hM
      rw [translateMatrix_eq_conj]
      exact hM.mul_mul_conjTranspose_same (shiftUnitary t)
    refine ⟨⟨hPSD hadm.1.1, ?_⟩, ?_⟩
    · have h1 : (1 : Matrix (Torus d L) (Torus d L) ℂ) -
          translateMatrix t (Φ.dm (W.image (· - t))) =
          translateMatrix t (1 - Φ.dm (W.image (· - t))) := by
        ext x y
        by_cases hxy : x = y
        · subst hxy; simp [translateMatrix]
        · have hxy' : x - t ≠ y - t := fun h => hxy (sub_left_inj.mp h)
          simp [translateMatrix, Matrix.one_apply, hxy, hxy']
      rw [h1]
      exact hPSD hadm.1.2
    · intro hU x hx y
      exact hadm.2 hU (x - t) (Finset.mem_image_of_mem _ hx) (y - t)

private lemma sum_translate_site {d L : ℕ} [NeZero L]
    (a b : Torus d L → ℝ) :
    ∑ t : Torus d L, ∑ x : Torus d L, a x * b (x - t) =
      (∑ x : Torus d L, a x) * (∑ y : Torus d L, b y) := by
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.subLeft x) b

private lemma sum_translate_heavy {d L : ℕ} [NeZero L] {U : Repulsion}
    (Φ : State d L U) (F : Torus d L → Finset (Torus d L) → ℝ) :
    ∑ t : Torus d L, ∑ W : Finset (Torus d L), (translateState Φ t).heavyLaw W * F t W =
      ∑ W₀ : Finset (Torus d L), Φ.heavyLaw W₀ * ∑ t : Torus d L, F t (W₀.image (· + t)) := by
  calc ∑ t : Torus d L, ∑ W : Finset (Torus d L), Φ.heavyLaw (W.image (· - t)) * F t W
      = ∑ t : Torus d L, ∑ W₀ : Finset (Torus d L), Φ.heavyLaw W₀ * F t (W₀.image (· + t)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        let e : Finset (Torus d L) ≃ Finset (Torus d L) :=
          { toFun := fun W₀ => W₀.image (· + t)
            invFun := fun W => W.image (· - t)
            left_inv := fun W₀ => by ext x; simp [sub_eq_add_neg]
            right_inv := fun W => by ext x; simp [sub_eq_add_neg] }
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun W₀ _ => ?_
        have hEq : (W₀.image (· + t)).image (· - t) = W₀ := by ext x; simp [sub_eq_add_neg]
        simp only [e, Equiv.coe_fn_mk, hEq]
    _ = ∑ W₀ : Finset (Torus d L), ∑ t : Torus d L, Φ.heavyLaw W₀ * F t (W₀.image (· + t)) :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun W₀ _ => (Finset.mul_sum ..).symm

private lemma shannonEnt_marginal_translateState {d L : ℕ} [NeZero L] {U : Repulsion}
    (Φ : State d L U) (t : Torus d L) (Y : Finset (Torus d L)) :
    shannonEnt (marginalLaw (translateState Φ t).heavyLaw Y) =
      shannonEnt (marginalLaw Φ.heavyLaw (Y.image (· - t))) := by
  let e : Finset (Torus d L) ≃ Finset (Torus d L) :=
    { toFun := fun S => S.image (· + t)
      invFun := fun S => S.image (· - t)
      left_inv := fun S => by ext x; simp [sub_eq_add_neg]
      right_inv := fun S => by ext x; simp [sub_eq_add_neg] }
  simp only [shannonEnt]
  congr 1
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hLaw : marginalLaw (translateState Φ t).heavyLaw Y (e S) =
      marginalLaw Φ.heavyLaw (Y.image (· - t)) S := by
    simp only [marginalLaw, translateState]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun W₀ _ => ?_
    have h1 : (e W₀).image (· - t) = W₀ := e.left_inv W₀
    have h2 : (e W₀ ∩ Y = e S) ↔ (W₀ ∩ Y.image (· - t) = S) := by
      constructor
      · intro h
        ext x
        have hx := Finset.ext_iff.mp h (x + t)
        simp only [e, Equiv.coe_fn_mk, Finset.mem_inter, Finset.mem_image] at hx ⊢
        constructor
        · rintro ⟨hxW, ⟨y, hyY, hyx⟩⟩
          have : x + t ∈ Y := by rwa [← hyx, sub_add_cancel]
          obtain ⟨z, hzS, hzx⟩ := hx.mp ⟨⟨x, hxW, rfl⟩, this⟩
          have : z = x := add_right_cancel hzx
          rwa [← this]
        · intro hxS
          obtain ⟨⟨z, hzW, hzx⟩, hxtY⟩ := hx.mpr ⟨x, hxS, rfl⟩
          have : z = x := add_right_cancel hzx
          exact ⟨this ▸ hzW, ⟨x + t, hxtY, add_sub_cancel_right x t⟩⟩
      · intro h
        ext x
        have hx := Finset.ext_iff.mp h (x - t)
        simp only [e, Equiv.coe_fn_mk, Finset.mem_inter, Finset.mem_image] at hx ⊢
        constructor
        · rintro ⟨⟨z, hzW, hzx⟩, hxY⟩
          have hz : z = x - t := by rw [← hzx, add_sub_cancel_right]
          have : x - t ∈ S := hx.mp ⟨hz ▸ hzW, ⟨x, hxY, rfl⟩⟩
          exact ⟨x - t, this, sub_add_cancel x t⟩
        · rintro ⟨z, hzS, hzx⟩
          have hz : z = x - t := by rw [← hzx, add_sub_cancel_right]
          obtain ⟨hxW, ⟨y, hyY, hyx⟩⟩ := hx.mpr (hz ▸ hzS)
          have : y = x := sub_left_inj.mp hyx
          exact ⟨⟨x - t, hxW, sub_add_cancel x t⟩, this ▸ hyY⟩
    simp [h1, h2]
  rw [hLaw]

private lemma shearer_translateState {d L : ℕ} [NeZero L] {U : Repulsion}
    (Φ : State d L U) (Y : Finset (Torus d L)) :
    ((Y.card : ℝ) / ((L ^ d : ℕ) : ℝ)) * shannonEnt Φ.heavyLaw ≤
      (∑ t : Torus d L, shannonEnt (marginalLaw (translateState Φ t).heavyLaw Y)) /
        ((L ^ d : ℕ) : ℝ) := by
  have h := shannonEnt_shearer_translates Φ.heavyLaw Φ.heavyLaw_nonneg Φ.heavyLaw_sum Y
  refine le_trans h (le_of_eq ?_)
  congr 1
  rw [← Equiv.sum_comp (Equiv.neg (Torus d L))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [shannonEnt_marginal_translateState]
  congr 2
  ext x
  simp [sub_eq_add_neg]

/-! ### 2. Coexistence Uniqueness and Minimizer Properties -/

private lemma phiE_le_restrictedFe {d L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (U : Repulsion) (T : ℝ) (hT : 0 < T) (μ μL b : ℝ) (s : ℕ) (f : State d L U) :
    phiE d L U T μ μL b s * ((L ^ d : ℕ) : ℝ) ≤ restrictedFe d L U T μ μL b s f := by
  have hN : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := torus_card_pos d L
  have hbdd : BddBelow
      {v : ℝ | ∃ g : State d L U, v = restrictedFe d L U T μ μL b s g / ((L ^ d : ℕ) : ℝ)} := by
    refine ⟨-finitePressure d L U T μ μL, ?_⟩
    rintro v ⟨g, rfl⟩
    have hfg := freeEnergyFunc_ge_neg_finitePressure hL U T hT μ μL g
    have hpen : 0 ≤ (((L ^ d : ℕ) : ℝ) / (s : ℝ)) * max 0 (heavyDensityFinite g - 3 * b) :=
      mul_nonneg (div_nonneg hN.le (Nat.cast_nonneg s)) (le_max_left _ _)
    rw [le_div_iff₀ hN]
    unfold restrictedFe
    linarith
  have hle := csInf_le hbdd ⟨f, rfl⟩
  exact (le_div_iff₀ hN).mp hle

private lemma phiH_le_restrictedFh {d L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (U : Repulsion) (T : ℝ) (hT : 0 < T) (μ μL b : ℝ) (s : ℕ) (f : State d L U) :
    phiH d L U T μ μL b s * ((L ^ d : ℕ) : ℝ) ≤ restrictedFh d L U T μ μL b s f := by
  have hN : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := torus_card_pos d L
  have hbdd : BddBelow
      {v : ℝ | ∃ g : State d L U, v = restrictedFh d L U T μ μL b s g / ((L ^ d : ℕ) : ℝ)} := by
    refine ⟨-finitePressure d L U T μ μL, ?_⟩
    rintro v ⟨g, rfl⟩
    have hfg := freeEnergyFunc_ge_neg_finitePressure hL U T hT μ μL g
    have hpen : 0 ≤ (((L ^ d : ℕ) : ℝ) / (s : ℝ)) * max 0 (1 - 3 * b - heavyDensityFinite g) :=
      mul_nonneg (div_nonneg hN.le (Nat.cast_nonneg s)) (le_max_left _ _)
    rw [le_div_iff₀ hN]
    unfold restrictedFh
    linarith
  have hle := csInf_le hbdd ⟨f, rfl⟩
  exact (le_div_iff₀ hN).mp hle

private lemma phiH_le_neg_muL {d L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (U : Repulsion) (T : ℝ) (hT : 0 < T) (μ μL b : ℝ) (hb : 0 ≤ b) (s : ℕ) :
    phiH d L U T μ μL b s ≤ -μL := by
  let fFull : State d L U :=
    { heavyLaw := fun W => if W = Finset.univ then 1 else 0
      heavyLaw_nonneg := fun W => by split_ifs <;> norm_num
      heavyLaw_sum := by simp
      dm := fun _ => 0
      dm_admissible := fun _ => ⟨isOneParticleDM_zero, fun _ _ _ _ => rfl⟩ }
  have hN : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := torus_card_pos d L
  have hg : heavyDensityFinite fFull = 1 := by
    simp [heavyDensityFinite, fFull, card_univ_torus, div_self hN.ne']
  have hShan : shannonEnt fFull.heavyLaw = 0 := by
    simp only [shannonEnt, fFull]
    have : ∀ W : Finset (Torus d L),
        (if W = Finset.univ then (1 : ℝ) else 0) *
          Real.log (if W = Finset.univ then (1 : ℝ) else 0) = 0 := by
      intro W; split_ifs <;> simp
    simp [this]
  have hF : restrictedFh d L U T μ μL b s fFull = -μL * ((L ^ d : ℕ) : ℝ) := by
    simp only [restrictedFh, freeEnergyFunc, hg, hShan, mul_zero, sub_zero]
    have hmax : max 0 (1 - 3 * b - 1) = 0 := max_eq_left (by linarith)
    rw [hmax, mul_zero, add_zero]
    simp [fFull, elecEnergy_zero, trBinEnt_zero, card_univ_torus]
  have hle := phiH_le_restrictedFh hL U T hT μ μL b s fFull
  rw [hF] at hle
  nlinarith

private lemma heavyDensityFinite_mem_Icc {d L : ℕ} [NeZero L] {U : Repulsion}
    (f : State d L U) :
    0 ≤ heavyDensityFinite f ∧ heavyDensityFinite f ≤ 1 := by
  have hN : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := torus_card_pos d L
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun W _ =>
      mul_nonneg (f.heavyLaw_nonneg W) (Nat.cast_nonneg _)) hN.le
  · unfold heavyDensityFinite
    rw [div_le_one hN]
    calc ∑ W : Finset (Torus d L), f.heavyLaw W * (W.card : ℝ)
        ≤ ∑ W : Finset (Torus d L), f.heavyLaw W * ((L ^ d : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left ?_ (f.heavyLaw_nonneg W)
          exact_mod_cast (Finset.card_le_univ W).trans_eq (card_univ_torus d L)
      _ = ((L ^ d : ℕ) : ℝ) := by rw [← Finset.sum_mul, f.heavyLaw_sum, one_mul]

set_option maxHeartbeats 800000 in
private lemma coexistence_minimizers (d : ℕ) (hd : 2 ≤ d) (K : Set ℝ) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ))) :
    ∃ c_star U_min : ℝ, 0 < c_star ∧ 6 ≤ U_min ∧
      ∀ μ ∈ K, ∀ (U : Repulsion), U.ge U_min →
        ∀ (b η T : ℝ) (s : ℕ),
          0 < b → b ≤ 1 / 16 → 1 ≤ s →
          0 < η → η ≤ b / (4 * (s : ℝ)) → 0 < T → T ≤ η / 8 →
          ∃ L₀ : ℕ, 3 * s ≤ L₀ ∧
            ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
              ∀ (μL : ℝ),
                |μL - freePressureZero d μ| ≤ η →
                phiE d L U T μ μL b s = phiH d L U T μ μL b s →
                -freePressureZero d μ - 4 * η ≤ phiE d L U T μ μL b s ∧
                phiE d L U T μ μL b s ≤ min (-freePressureL d L T μ) (-μL) ∧
                (∃ Φe : State d L U,
                  restrictedFe d L U T μ μL b s Φe =
                    phiE d L U T μ μL b s * ((L ^ d : ℕ) : ℝ) ∧
                  heavyDensityFinite Φe ≤ 4 * b ∧
                  (∑ W : Finset (Torus d L), Φe.heavyLaw W * (bdryCard W : ℝ)) ≤
                    (6 / c_star) * η * ((L ^ d : ℕ) : ℝ)) ∧
                (∃ Φh : State d L U,
                  restrictedFh d L U T μ μL b s Φh =
                    phiH d L U T μ μL b s * ((L ^ d : ℕ) : ℝ) ∧
                  1 - 4 * b ≤ heavyDensityFinite Φh ∧
                  elecDensityFinite Φh ≤ 5 * b) := by
  obtain ⟨c_star, U_ap, C_ap, hc_pos, hUap_pos, hCap_pos, hap⟩ :=
    apriori_freeEnergy_lower d hd K hK_comp hK_sub
  obtain ⟨C_31, hC31_pos, h31⟩ := lemma_3_1 d hd K hK_comp hK_sub
  refine ⟨c_star, max (max U_ap C_31) 6, hc_pos, le_max_right _ _, ?_⟩
  intro μ hμ U hU b η T s hb hb16 hs hη hηb hT hTη
  have hU_ap : U.ge U_ap := by
    cases U with
    | finite u => exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hU
    | infinite => trivial
  have hU_31 : U.ge C_31 := by
    cases U with
    | finite u => exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hU
    | infinite => trivial
  have hU_6 : U.ge 6 := by
    cases U with
    | finite u => exact le_trans (le_max_right _ _) hU
    | infinite => trivial
  obtain ⟨L₀_31, hL0_31, h31_at⟩ := h31 b hb hb16 s hs η hη hηb
  let L₀ : ℕ := max (max (3 * s) L₀_31) (Nat.ceil (2 * C_ap / η) + 1)
  refine ⟨L₀, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro L _ hL μL hμL hEqPhi
  have hL3 : 3 ≤ L := by omega
  have hN : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := torus_card_pos d L
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hsη_le : (s : ℝ) * η ≤ b / 4 := by
    have := mul_le_mul_of_nonneg_left hηb hs_pos.le
    have hsimp : (s : ℝ) * (b / (4 * (s : ℝ))) = b / 4 := by field_simp [hs_pos.ne']
    linarith
  have hCapL : C_ap / (L : ℝ) ≤ η / 2 := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hceil : 2 * C_ap / η ≤ (L : ℝ) := by
      have h1 : 2 * C_ap / η ≤ (Nat.ceil (2 * C_ap / η) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (2 * C_ap / η) : ℝ) ≤ (L₀ : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) (le_max_right _ _)
      have h3 : (L₀ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    rw [div_le_iff₀ hL_pos]
    have := mul_le_mul_of_nonneg_left hceil hη.le
    have : η * (2 * C_ap / η) = 2 * C_ap := by field_simp [hη.ne']
    linarith
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hL_pow_div : ((L ^ (d - 1) : ℕ) : ℝ) / ((L ^ d : ℕ) : ℝ) = 1 / (L : ℝ) := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel (by omega)
    have hpow : ((L ^ d : ℕ) : ℝ) = ((L ^ (d - 1) : ℕ) : ℝ) * (L : ℝ) := by
      conv_lhs => rw [← hd1, pow_succ]
      push_cast; rfl
    rw [hpow]
    have h1 : (0 : ℝ) < ((L ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) (d - 1)
    field_simp [h1.ne', hL_pos.ne']
  -- Reusable a priori bound for any state `f` and `μh` with `|μh - p₀| ≤ η`
  let uPenOf : State d L U → ℝ := fun f =>
    match U with
    | .finite u => (u / 2) * ∑ W : Finset (Torus d L), f.heavyLaw W * ∑ x ∈ W, (f.dm W x x).re
    | .infinite => 0
  have huPenOf_nonneg : ∀ f : State d L U, 0 ≤ uPenOf f / ((L ^ d : ℕ) : ℝ) := fun f => by
    cases U with
    | finite u =>
      have hu6 : (6 : ℝ) ≤ u := hU_6
      refine div_nonneg (mul_nonneg (by linarith) (Finset.sum_nonneg fun W _ =>
        mul_nonneg (f.heavyLaw_nonneg W) (Finset.sum_nonneg fun x _ =>
          posSemidef_diag_re_nonneg (f.dm_admissible W).1.1 x))) hN.le
    | infinite => simp [uPenOf]
  have hApriori : ∀ (μh : ℝ), |μh - freePressureZero d μ| ≤ η → ∀ (f : State d L U),
      -freePressureZero d μ - (7 / 4 : ℝ) * η +
        (1 / 2 : ℝ) * c_star *
          ((∑ W : Finset (Torus d L), f.heavyLaw W * (bdryCard W : ℝ)) / ((L ^ d : ℕ) : ℝ)) +
        uPenOf f / ((L ^ d : ℕ) : ℝ) ≤
      freeEnergyFunc d L U T μ μh f / ((L ^ d : ℕ) : ℝ) := by
    intro μh hμh f
    have ha := hap μ hμ μh U hU_ap T hT L hL3 f
    have ⟨hg0, hg1⟩ := heavyDensityFinite_mem_Icc f
    have hlin : -freePressureZero d μ - η ≤
        -freePressureZero d μ * (1 - heavyDensityFinite f) - μh * heavyDensityFinite f := by
      have hdiff : -freePressureZero d μ * (1 - heavyDensityFinite f) - μh * heavyDensityFinite f =
          -freePressureZero d μ + (freePressureZero d μ - μh) * heavyDensityFinite f := by ring
      rw [hdiff]
      have h1 : -η ≤ freePressureZero d μ - μh := by linarith [(abs_le.mp hμh).2]
      nlinarith
    have hdiv := div_le_div_of_nonneg_right ha hN.le
    have hT2 : 2 * T * Real.log 2 ≤ η / 4 := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith
    have hCap' : C_ap * ((L ^ (d - 1) : ℕ) : ℝ) / ((L ^ d : ℕ) : ℝ) ≤ η / 2 := by
      rw [mul_div_assoc, hL_pow_div, mul_one_div]; exact hCapL
    have hsimp :
        (-freePressureZero d μ * (1 - heavyDensityFinite f) * ((L ^ d : ℕ) : ℝ) -
          μh * heavyDensityFinite f * ((L ^ d : ℕ) : ℝ) +
          (1 / 2 : ℝ) * c_star * (∑ W, f.heavyLaw W * (bdryCard W : ℝ)) +
          uPenOf f - 2 * T * Real.log 2 * ((L ^ d : ℕ) : ℝ) -
          C_ap * ((L ^ (d - 1) : ℕ) : ℝ)) / ((L ^ d : ℕ) : ℝ) =
        (-freePressureZero d μ * (1 - heavyDensityFinite f) - μh * heavyDensityFinite f) +
          (1 / 2 : ℝ) * c_star * ((∑ W, f.heavyLaw W * (bdryCard W : ℝ)) / ((L ^ d : ℕ) : ℝ)) +
          uPenOf f / ((L ^ d : ℕ) : ℝ) - 2 * T * Real.log 2 -
          C_ap * ((L ^ (d - 1) : ℕ) : ℝ) / ((L ^ d : ℕ) : ℝ) := by
      field_simp [hN.ne']
    have hdiv' : (-freePressureZero d μ * (1 - heavyDensityFinite f) * ((L ^ d : ℕ) : ℝ) -
          μh * heavyDensityFinite f * ((L ^ d : ℕ) : ℝ) +
          (1 / 2 : ℝ) * c_star * (∑ W, f.heavyLaw W * (bdryCard W : ℝ)) +
          uPenOf f - 2 * T * Real.log 2 * ((L ^ d : ℕ) : ℝ) -
          C_ap * ((L ^ (d - 1) : ℕ) : ℝ)) / ((L ^ d : ℕ) : ℝ) ≤
        freeEnergyFunc d L U T μ μh f / ((L ^ d : ℕ) : ℝ) := by
      cases U <;> exact hdiv
    rw [hsimp] at hdiv'
    linarith
  -- Near-minimizer density bounds
  have hNearE : ∀ (μh : ℝ), |μh - freePressureZero d μ| ≤ η → ∀ (f : State d L U) (ε : ℝ),
      0 ≤ ε → ε ≤ η / 4 →
      restrictedFe d L U T μ μh b s f / ((L ^ d : ℕ) : ℝ) ≤ -freePressureZero d μ + η + ε →
      heavyDensityFinite f ≤ 4 * b ∧
      (∑ W : Finset (Torus d L), f.heavyLaw W * (bdryCard W : ℝ)) ≤
        (6 / c_star) * η * ((L ^ d : ℕ) : ℝ) := by
    intro μh hμh f ε hε0 hε hle
    have ha := hApriori μh hμh f
    have hbdry0 : 0 ≤ (∑ W, f.heavyLaw W * (bdryCard W : ℝ)) / ((L ^ d : ℕ) : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun W _ => mul_nonneg (f.heavyLaw_nonneg W) (Nat.cast_nonneg _))
        hN.le
    have huPen0 : 0 ≤ uPenOf f / ((L ^ d : ℕ) : ℝ) := huPenOf_nonneg f
    have hrest : restrictedFe d L U T μ μh b s f / ((L ^ d : ℕ) : ℝ) =
        freeEnergyFunc d L U T μ μh f / ((L ^ d : ℕ) : ℝ) +
          (1 / (s : ℝ)) * max 0 (heavyDensityFinite f - 3 * b) := by
      unfold restrictedFe; field_simp [hN.ne', hs_pos.ne']
    rw [hrest] at hle
    have hpen_nonneg : 0 ≤ (1 / (s : ℝ)) * max 0 (heavyDensityFinite f - 3 * b) :=
      mul_nonneg (by positivity) (le_max_left _ _)
    have h1 : (1 / (s : ℝ)) * (heavyDensityFinite f - 3 * b) ≤ 3 * η := by
      have hmax : heavyDensityFinite f - 3 * b ≤ max 0 (heavyDensityFinite f - 3 * b) :=
        le_max_right _ _
      have hcb : 0 ≤ (1 / 2 : ℝ) * c_star *
          ((∑ W, f.heavyLaw W * (bdryCard W : ℝ)) / ((L ^ d : ℕ) : ℝ)) := by positivity
      have : (1 / (s : ℝ)) * max 0 (heavyDensityFinite f - 3 * b) ≤ 3 * η := by linarith
      nlinarith [div_pos one_pos hs_pos]
    have hg : heavyDensityFinite f ≤ 4 * b := by
      have := mul_le_mul_of_nonneg_left h1 hs_pos.le
      have hsimp : (s : ℝ) * ((1 / (s : ℝ)) * (heavyDensityFinite f - 3 * b)) =
          heavyDensityFinite f - 3 * b := by field_simp [hs_pos.ne']
      linarith
    have hbdry : (∑ W, f.heavyLaw W * (bdryCard W : ℝ)) ≤ (6 / c_star) * η * ((L ^ d : ℕ) : ℝ) := by
      have h2 : (1 / 2 : ℝ) * c_star *
          ((∑ W, f.heavyLaw W * (bdryCard W : ℝ)) / ((L ^ d : ℕ) : ℝ)) ≤ 3 * η := by linarith
      rw [← div_le_iff₀ hN]
      have := mul_le_mul_of_nonneg_left h2 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc_pos.le)
      have hsimp1 : (2 / c_star) * ((1 / 2 : ℝ) * c_star *
          ((∑ W, f.heavyLaw W * (bdryCard W : ℝ)) / ((L ^ d : ℕ) : ℝ))) =
          (∑ W, f.heavyLaw W * (bdryCard W : ℝ)) / ((L ^ d : ℕ) : ℝ) := by
        field_simp [hc_pos.ne']
      have hsimp2 : (2 / c_star) * (3 * η) = (6 / c_star) * η := by ring
      linarith
    exact ⟨hg, hbdry⟩
  have hNearH : ∀ (μh : ℝ), |μh - freePressureZero d μ| ≤ η → ∀ (f : State d L U) (ε : ℝ),
      0 ≤ ε → ε ≤ η / 4 →
      restrictedFh d L U T μ μh b s f / ((L ^ d : ℕ) : ℝ) ≤ -freePressureZero d μ + η + ε →
      1 - 4 * b ≤ heavyDensityFinite f ∧ elecDensityFinite f ≤ 5 * b := by
    intro μh hμh f ε hε0 hε hle
    have ha := hApriori μh hμh f
    have hbdry0 : 0 ≤ (∑ W, f.heavyLaw W * (bdryCard W : ℝ)) / ((L ^ d : ℕ) : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun W _ => mul_nonneg (f.heavyLaw_nonneg W) (Nat.cast_nonneg _))
        hN.le
    have huPen0 : 0 ≤ uPenOf f / ((L ^ d : ℕ) : ℝ) := huPenOf_nonneg f
    have hrest : restrictedFh d L U T μ μh b s f / ((L ^ d : ℕ) : ℝ) =
        freeEnergyFunc d L U T μ μh f / ((L ^ d : ℕ) : ℝ) +
          (1 / (s : ℝ)) * max 0 (1 - 3 * b - heavyDensityFinite f) := by
      unfold restrictedFh; field_simp [hN.ne', hs_pos.ne']
    rw [hrest] at hle
    have hpen_nonneg : 0 ≤ (1 / (s : ℝ)) * max 0 (1 - 3 * b - heavyDensityFinite f) :=
      mul_nonneg (by positivity) (le_max_left _ _)
    have hcb : 0 ≤ (1 / 2 : ℝ) * c_star *
        ((∑ W, f.heavyLaw W * (bdryCard W : ℝ)) / ((L ^ d : ℕ) : ℝ)) := by positivity
    have h1 : (1 / (s : ℝ)) * (1 - 3 * b - heavyDensityFinite f) ≤ 3 * η := by
      have hmax : 1 - 3 * b - heavyDensityFinite f ≤ max 0 (1 - 3 * b - heavyDensityFinite f) :=
        le_max_right _ _
      have : (1 / (s : ℝ)) * max 0 (1 - 3 * b - heavyDensityFinite f) ≤ 3 * η := by linarith
      nlinarith [div_pos one_pos hs_pos]
    have hg : 1 - 4 * b ≤ heavyDensityFinite f := by
      have := mul_le_mul_of_nonneg_left h1 hs_pos.le
      have hsimp : (s : ℝ) * ((1 / (s : ℝ)) * (1 - 3 * b - heavyDensityFinite f)) =
          1 - 3 * b - heavyDensityFinite f := by field_simp [hs_pos.ne']
      linarith
    have hW_elec : (∑ W : Finset (Torus d L), f.heavyLaw W * ∑ x ∈ W, (f.dm W x x).re) /
        ((L ^ d : ℕ) : ℝ) ≤ b := by
      cases U with
      | finite u =>
        have hu6 : (6 : ℝ) ≤ u := hU_6
        have hpen_u : ((u / 2) * ∑ W, f.heavyLaw W * ∑ x ∈ W, (f.dm W x x).re) /
            ((L ^ d : ℕ) : ℝ) ≤ 3 * η := by
          have : uPenOf f / ((L ^ d : ℕ) : ℝ) ≤ 3 * η := by linarith
          simpa [uPenOf] using this
        have hsum_nonneg : 0 ≤ (∑ W, f.heavyLaw W * ∑ x ∈ W, (f.dm W x x).re) / ((L ^ d : ℕ) : ℝ) :=
          div_nonneg (Finset.sum_nonneg fun W _ => mul_nonneg (f.heavyLaw_nonneg W)
            (Finset.sum_nonneg fun x _ => posSemidef_diag_re_nonneg (f.dm_admissible W).1.1 x)) hN.le
        have h3 : 3 * ((∑ W, f.heavyLaw W * ∑ x ∈ W, (f.dm W x x).re) / ((L ^ d : ℕ) : ℝ)) ≤ 3 * η := by
          calc 3 * ((∑ W, f.heavyLaw W * ∑ x ∈ W, (f.dm W x x).re) / ((L ^ d : ℕ) : ℝ))
              ≤ (u / 2) * ((∑ W, f.heavyLaw W * ∑ x ∈ W, (f.dm W x x).re) / ((L ^ d : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right (by linarith) hsum_nonneg
            _ = ((u / 2) * ∑ W, f.heavyLaw W * ∑ x ∈ W, (f.dm W x x).re) / ((L ^ d : ℕ) : ℝ) := by ring
            _ ≤ 3 * η := hpen_u
        have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        have hη_le_b : η ≤ b := by nlinarith [hsη_le]
        linarith
      | infinite =>
        have hzero : ∑ W : Finset (Torus d L), f.heavyLaw W * ∑ x ∈ W, (f.dm W x x).re = 0 := by
          refine Finset.sum_eq_zero fun W _ => ?_
          have : ∑ x ∈ W, (f.dm W x x).re = 0 :=
            Finset.sum_eq_zero fun x hx => by simp [(f.dm_admissible W).2 rfl x hx x]
          simp [this]
        rw [hzero, zero_div]; linarith
    have helec : elecDensityFinite f ≤ 5 * b := by
      have htr : ∀ W : Finset (Torus d L), (f.dm W).trace.re ≤
          (((L ^ d : ℕ) : ℝ) - (W.card : ℝ)) + ∑ x ∈ W, (f.dm W x x).re := by
        intro W
        simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
        rw [← Finset.sum_add_sum_compl W (fun x => (f.dm W x x).re)]
        have hcomp : ∑ x ∈ Wᶜ, (f.dm W x x).re ≤ (((L ^ d : ℕ) : ℝ) - (W.card : ℝ)) := by
          calc ∑ x ∈ Wᶜ, (f.dm W x x).re ≤ ∑ _x ∈ Wᶜ, (1 : ℝ) :=
                Finset.sum_le_sum fun x _ => isOneParticleDM_diag_re_le_one (f.dm_admissible W).1 x
            _ = (Wᶜ.card : ℝ) := by simp
            _ = ((L ^ d : ℕ) : ℝ) - (W.card : ℝ) := by
                rw [Finset.card_compl, card_torus, Nat.cast_sub (Finset.card_le_univ W |>.trans_eq (card_univ_torus d L))]
        linarith
      have hsum : ∑ W : Finset (Torus d L), f.heavyLaw W * (f.dm W).trace.re ≤
          ((L ^ d : ℕ) : ℝ) - ∑ W, f.heavyLaw W * (W.card : ℝ) +
          ∑ W, f.heavyLaw W * ∑ x ∈ W, (f.dm W x x).re := by
        calc ∑ W, f.heavyLaw W * (f.dm W).trace.re
            ≤ ∑ W, f.heavyLaw W * ((((L ^ d : ℕ) : ℝ) - (W.card : ℝ)) + ∑ x ∈ W, (f.dm W x x).re) :=
              Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left (htr W) (f.heavyLaw_nonneg W)
          _ = (∑ W, f.heavyLaw W * ((L ^ d : ℕ) : ℝ)) - (∑ W, f.heavyLaw W * (W.card : ℝ)) +
              (∑ W, f.heavyLaw W * ∑ x ∈ W, (f.dm W x x).re) := by
              simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = _ := by rw [← Finset.sum_mul, f.heavyLaw_sum, one_mul]
      have hdiv := div_le_div_of_nonneg_right hsum hN.le
      unfold elecDensityFinite heavyDensityFinite at *
      have hsimp : (((L ^ d : ℕ) : ℝ) - (∑ W, f.heavyLaw W * (W.card : ℝ)) +
          ∑ W, f.heavyLaw W * ∑ x ∈ W, (f.dm W x x).re) / ((L ^ d : ℕ) : ℝ) =
          1 - (∑ W, f.heavyLaw W * (W.card : ℝ)) / ((L ^ d : ℕ) : ℝ) +
          (∑ W, f.heavyLaw W * ∑ x ∈ W, (f.dm W x x).re) / ((L ^ d : ℕ) : ℝ) := by
        field_simp [hN.ne']
      linarith
    exact ⟨hg, helec⟩
  -- Invoke lemma_3_1 to get coexistence point μ₀ and minimizers Φe, Φh
  have hL_31 : L₀_31 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  obtain ⟨μ₀, hμ₀, hEq0, hphi0_lo, hphi0_hi, ⟨Φe, hΦe⟩, ⟨Φh, hΦh⟩, _, _⟩ :=
    h31_at μ hμ U hU_31 T hT hTη L hL_31
  -- Show μL = μ₀
  have hμEq : μL = μ₀ := by
    have hphiL_le : phiE d L U T μ μL b s ≤ -freePressureZero d μ + η := by
      rw [hEqPhi]
      have := phiH_le_neg_muL (d := d) hL3 U T hT μ μL b hb.le s
      linarith [(abs_le.mp hμL).1]
    have hphi0_le : phiE d L U T μ μ₀ b s ≤ -freePressureZero d μ + η := by
      have : phiE d L U T μ μ₀ b s ≤ -μ₀ := le_trans hphi0_hi (min_le_right _ _)
      linarith [(abs_le.mp hμ₀).1]
    have hgΦe : heavyDensityFinite Φe ≤ 4 * b :=
      (hNearE μ₀ hμ₀ Φe 0 le_rfl (by linarith) (by linarith)).1
    have hgΦh : 1 - 4 * b ≤ heavyDensityFinite Φh :=
      (hNearH μ₀ hμ₀ Φh 0 le_rfl (by linarith) (by rw [← hEq0] at hΦh; linarith)).1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- Case μL < μ₀
      have hFe_shift : restrictedFe d L U T μ μL b s Φe / ((L ^ d : ℕ) : ℝ) =
          phiE d L U T μ μ₀ b s + (μ₀ - μL) * heavyDensityFinite Φe := by
        have hdiff : restrictedFe d L U T μ μL b s Φe - restrictedFe d L U T μ μ₀ b s Φe =
            (μ₀ - μL) * ∑ W, Φe.heavyLaw W * (W.card : ℝ) := by
          simp only [restrictedFe, freeEnergyFunc]
          have : (∑ W, Φe.heavyLaw W * (elecEnergy U μ W (Φe.dm W) - T * trBinEnt (Φe.dm W) -
                μL * (W.card : ℝ))) -
              (∑ W, Φe.heavyLaw W * (elecEnergy U μ W (Φe.dm W) - T * trBinEnt (Φe.dm W) -
                μ₀ * (W.card : ℝ))) =
              (μ₀ - μL) * ∑ W, Φe.heavyLaw W * (W.card : ℝ) := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun W _ => by ring
          linarith
        unfold heavyDensityFinite
        rw [← hΦe]; field_simp [hN.ne']; linarith
      have hphiE_L_ub : phiE d L U T μ μL b s ≤ phiE d L U T μ μ₀ b s + (1 / 4 : ℝ) * (μ₀ - μL) := by
        have h1 : phiE d L U T μ μL b s ≤ restrictedFe d L U T μ μL b s Φe / ((L ^ d : ℕ) : ℝ) :=
          (le_div_iff₀ hN).mpr (phiE_le_restrictedFe hL3 U T hT μ μL b s Φe)
        nlinarith
      let ε : ℝ := min (η / 4) ((μ₀ - μL) / 4)
      have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
      have hneSet : ({v : ℝ | ∃ f : State d L U,
          v = restrictedFh d L U T μ μL b s f / ((L ^ d : ℕ) : ℝ)}).Nonempty :=
        ⟨_, Φh, rfl⟩
      obtain ⟨v, ⟨f, rfl⟩, hv⟩ := Real.lt_sInf_add_pos hneSet hε_pos
      change restrictedFh d L U T μ μL b s f / ((L ^ d : ℕ) : ℝ) < phiH d L U T μ μL b s + ε at hv
      have hgf : 1 - 4 * b ≤ heavyDensityFinite f :=
        (hNearH μL hμL f ε hε_pos.le (min_le_left _ _) (by rw [← hEqPhi] at hv; linarith)).1
      have hFh_shift : restrictedFh d L U T μ μ₀ b s f / ((L ^ d : ℕ) : ℝ) =
          restrictedFh d L U T μ μL b s f / ((L ^ d : ℕ) : ℝ) -
            (μ₀ - μL) * heavyDensityFinite f := by
        have hdiff : restrictedFh d L U T μ μ₀ b s f - restrictedFh d L U T μ μL b s f =
            -(μ₀ - μL) * ∑ W, f.heavyLaw W * (W.card : ℝ) := by
          simp only [restrictedFh, freeEnergyFunc]
          have : (∑ W, f.heavyLaw W * (elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) -
                μ₀ * (W.card : ℝ))) -
              (∑ W, f.heavyLaw W * (elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) -
                μL * (W.card : ℝ))) =
              -(μ₀ - μL) * ∑ W, f.heavyLaw W * (W.card : ℝ) := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun W _ => by ring
          linarith
        unfold heavyDensityFinite
        field_simp [hN.ne']; linarith
      have hphiH_0_ub : phiH d L U T μ μ₀ b s ≤
          restrictedFh d L U T μ μ₀ b s f / ((L ^ d : ℕ) : ℝ) :=
        (le_div_iff₀ hN).mpr (phiH_le_restrictedFh hL3 U T hT μ μ₀ b s f)
      have hε_le : ε ≤ (μ₀ - μL) / 4 := min_le_right _ _
      nlinarith [hphiE_L_ub, hFh_shift, hphiH_0_ub, hv, hgf, hε_le, hEqPhi, hEq0, hb16, hlt]
    · -- Case μ₀ < μL
      have hFh_shift : restrictedFh d L U T μ μL b s Φh / ((L ^ d : ℕ) : ℝ) =
          phiH d L U T μ μ₀ b s - (μL - μ₀) * heavyDensityFinite Φh := by
        have hdiff : restrictedFh d L U T μ μL b s Φh - restrictedFh d L U T μ μ₀ b s Φh =
            -(μL - μ₀) * ∑ W, Φh.heavyLaw W * (W.card : ℝ) := by
          simp only [restrictedFh, freeEnergyFunc]
          have : (∑ W, Φh.heavyLaw W * (elecEnergy U μ W (Φh.dm W) - T * trBinEnt (Φh.dm W) -
                μL * (W.card : ℝ))) -
              (∑ W, Φh.heavyLaw W * (elecEnergy U μ W (Φh.dm W) - T * trBinEnt (Φh.dm W) -
                μ₀ * (W.card : ℝ))) =
              -(μL - μ₀) * ∑ W, Φh.heavyLaw W * (W.card : ℝ) := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun W _ => by ring
          linarith
        unfold heavyDensityFinite
        rw [← hΦh]; field_simp [hN.ne']; linarith
      have hphiH_L_ub : phiH d L U T μ μL b s ≤ phiH d L U T μ μ₀ b s - (3 / 4 : ℝ) * (μL - μ₀) := by
        have h1 : phiH d L U T μ μL b s ≤ restrictedFh d L U T μ μL b s Φh / ((L ^ d : ℕ) : ℝ) :=
          (le_div_iff₀ hN).mpr (phiH_le_restrictedFh hL3 U T hT μ μL b s Φh)
        nlinarith
      let ε : ℝ := min (η / 4) ((μL - μ₀) / 4)
      have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
      have hneSet : ({v : ℝ | ∃ f : State d L U,
          v = restrictedFe d L U T μ μL b s f / ((L ^ d : ℕ) : ℝ)}).Nonempty :=
        ⟨_, Φe, rfl⟩
      obtain ⟨v, ⟨f, rfl⟩, hv⟩ := Real.lt_sInf_add_pos hneSet hε_pos
      change restrictedFe d L U T μ μL b s f / ((L ^ d : ℕ) : ℝ) < phiE d L U T μ μL b s + ε at hv
      have hgf : heavyDensityFinite f ≤ 4 * b :=
        (hNearE μL hμL f ε hε_pos.le (min_le_left _ _) (by linarith)).1
      have hFe_shift : restrictedFe d L U T μ μ₀ b s f / ((L ^ d : ℕ) : ℝ) =
          restrictedFe d L U T μ μL b s f / ((L ^ d : ℕ) : ℝ) +
            (μL - μ₀) * heavyDensityFinite f := by
        have hdiff : restrictedFe d L U T μ μ₀ b s f - restrictedFe d L U T μ μL b s f =
            (μL - μ₀) * ∑ W, f.heavyLaw W * (W.card : ℝ) := by
          simp only [restrictedFe, freeEnergyFunc]
          have : (∑ W, f.heavyLaw W * (elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) -
                μ₀ * (W.card : ℝ))) -
              (∑ W, f.heavyLaw W * (elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) -
                μL * (W.card : ℝ))) =
              (μL - μ₀) * ∑ W, f.heavyLaw W * (W.card : ℝ) := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun W _ => by ring
          linarith
        unfold heavyDensityFinite
        field_simp [hN.ne']; linarith
      have hphiE_0_ub : phiE d L U T μ μ₀ b s ≤
          restrictedFe d L U T μ μ₀ b s f / ((L ^ d : ℕ) : ℝ) :=
        (le_div_iff₀ hN).mpr (phiE_le_restrictedFe hL3 U T hT μ μ₀ b s f)
      have hε_le : ε ≤ (μL - μ₀) / 4 := min_le_right _ _
      nlinarith [hphiH_L_ub, hFe_shift, hphiE_0_ub, hv, hgf, hε_le, hEqPhi, hEq0, hb16, hgt]
  subst hμEq
  have hphiL_le : phiE d L U T μ μL b s ≤ -freePressureZero d μ + η := by
    have : phiE d L U T μ μL b s ≤ -μL := le_trans hphi0_hi (min_le_right _ _)
    linarith [(abs_le.mp hμL).1]
  have ⟨hgE, hbdryE⟩ := hNearE μL hμL Φe 0 le_rfl (by linarith) (by linarith)
  have ⟨hgH, helecH⟩ := hNearH μL hμL Φh 0 le_rfl (by linarith) (by rw [← hEq0] at hΦh; linarith)
  refine ⟨hphi0_lo, hphi0_hi, ⟨Φe, ?_, hgE, hbdryE⟩, ⟨Φh, ?_, hgH, helecH⟩⟩
  · exact (div_eq_iff hN.ne').mp hΦe
  · exact (div_eq_iff hN.ne').mp hΦh

/-! ### 3. Torus Geometry, Cube Grid, and Random-Shift Bounds (Eqs. (4.1)-(4.2)) -/

private lemma torusAdj_symm {d L : ℕ} {x y : Torus d L} (h : torusAdj x y) : torusAdj y x := by
  rcases h with ⟨j, hneq, hstep⟩
  exact ⟨j, fun i hi => (hneq i hi).symm, hstep.symm⟩

private lemma torusAdj_add_iff {d L : ℕ} (x y t : Torus d L) :
    torusAdj (x + t) (y + t) ↔ torusAdj x y := by
  constructor
  · rintro ⟨j, hneq, hstep⟩
    refine ⟨j, fun i hi => add_right_cancel (hneq i hi), ?_⟩
    rcases hstep with h | h
    · left; simp only [Pi.add_apply] at h; linear_combination h
    · right; simp only [Pi.add_apply] at h; linear_combination h
  · rintro ⟨j, hneq, hstep⟩
    refine ⟨j, fun i hi => by simp [hneq i hi], ?_⟩
    rcases hstep with h | h
    · left; simp [h]; ring
    · right; simp [h]; ring

private lemma torusAdj_sub_iff {d L : ℕ} (x y t : Torus d L) :
    torusAdj (x - t) (y - t) ↔ torusAdj x y := by
  simpa [sub_eq_add_neg] using torusAdj_add_iff x y (-t)

private lemma card_torusAdj_le {d L : ℕ} [NeZero L] (x : Torus d L) :
    (Finset.univ.filter fun y : Torus d L => torusAdj x y).card ≤ 2 * d := by
  let S : Finset (Torus d L) := Finset.univ.biUnion fun j : Fin d =>
    ({Function.update x j (x j + 1), Function.update x j (x j - 1)} : Finset (Torus d L))
  have hsub : Finset.univ.filter (fun y : Torus d L => torusAdj x y) ⊆ S := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨j, hneq, hstep⟩
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨j, ?_⟩
    rcases hstep with h | h
    · left; ext i; by_cases hi : i = j
      · subst hi; simp [h]
      · simp [hi, hneq i hi]
    · right; ext i; by_cases hi : i = j
      · subst hi; simp [eq_sub_of_add_eq h.symm]
      · simp [hi, hneq i hi]
  calc (Finset.univ.filter fun y : Torus d L => torusAdj x y).card
      ≤ S.card := Finset.card_le_card hsub
    _ ≤ ∑ j : Fin d, ({Function.update x j (x j + 1), Function.update x j (x j - 1)} :
          Finset (Torus d L)).card := Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin d, 2 := Finset.sum_le_sum fun j _ => Finset.card_insert_le _ _
    _ = 2 * d := by simp [mul_comm]

private lemma zmodDist_self {L : ℕ} [NeZero L] (a : ZMod L) : zmodDist a a = 0 := by
  simp [zmodDist]

private lemma zmodDist_comm {L : ℕ} [NeZero L] (a b : ZMod L) : zmodDist a b = zmodDist b a := by
  simp [zmodDist, min_comm]

private lemma zmodDist_eq_zero_iff {L : ℕ} [NeZero L] (a b : ZMod L) :
    zmodDist a b = 0 ↔ a = b := by
  simp only [zmodDist, Nat.min_eq_zero_iff, ZMod.val_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h) <;> [exact h; exact h.symm]
  · intro h; left; exact h

private lemma zmodDist_add_right {L : ℕ} [NeZero L] (a b c : ZMod L) :
    zmodDist (a + c) (b + c) = zmodDist a b := by
  simp [zmodDist]

private lemma zmodDist_sub_right {L : ℕ} [NeZero L] (a b c : ZMod L) :
    zmodDist (a - c) (b - c) = zmodDist a b := by
  simp [zmodDist]

private lemma zmod_val_sub_of_le {L : ℕ} [NeZero L] {x y : ZMod L} (h : y.val ≤ x.val) :
    (x - y).val = x.val - y.val := by
  have hlt : x.val - y.val < L := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt x)
  have hcast : ((x.val - y.val : ℕ) : ZMod L) = x - y := by
    apply eq_sub_of_add_eq
    calc ((x.val - y.val : ℕ) : ZMod L) + y
        = ((x.val - y.val : ℕ) : ZMod L) + (y.val : ZMod L) := by rw [ZMod.natCast_zmod_val]
      _ = ((x.val - y.val + y.val : ℕ) : ZMod L) := by rw [Nat.cast_add]
      _ = (x.val : ZMod L) := by rw [Nat.sub_add_cancel h]
      _ = x := ZMod.natCast_zmod_val x
  rw [← hcast, ZMod.val_natCast_of_lt hlt]

private lemma zmod_val_one_le {L : ℕ} [NeZero L] : (1 : ZMod L).val ≤ 1 := by
  rw [← Nat.cast_one, ZMod.val_natCast]
  exact Nat.mod_le 1 L

private lemma zmodDist_triangle {L : ℕ} [NeZero L] (a b c : ZMod L) :
    zmodDist a c ≤ zmodDist a b + zmodDist b c := by
  simp only [zmodDist]
  have h1 : min (a - c).val (c - a).val ≤ (a - b).val + (b - c).val := by
    refine le_trans (min_le_left _ _) ?_
    have : a - c = (a - b) + (b - c) := by ring
    rw [this]; exact ZMod.val_add_le _ _
  have h2 : min (a - c).val (c - a).val ≤ (b - a).val + (c - b).val := by
    refine le_trans (min_le_right _ _) ?_
    have : c - a = (c - b) + (b - a) := by ring
    rw [this, add_comm (b - a).val]; exact ZMod.val_add_le _ _
  have h3 : min (a - c).val (c - a).val ≤ (a - b).val + (c - b).val := by
    by_cases h : (c - b).val ≤ (a - b).val
    · refine le_trans (min_le_left _ _) ?_
      have : a - c = (a - b) - (c - b) := by ring
      rw [this, zmod_val_sub_of_le h]; omega
    · refine le_trans (min_le_right _ _) ?_
      have : c - a = (c - b) - (a - b) := by ring
      rw [this, zmod_val_sub_of_le (le_of_not_ge h)]; omega
  have h4 : min (a - c).val (c - a).val ≤ (b - a).val + (b - c).val := by
    by_cases h : (b - c).val ≤ (b - a).val
    · refine le_trans (min_le_right _ _) ?_
      have : c - a = (b - a) - (b - c) := by ring
      rw [this, zmod_val_sub_of_le h]; omega
    · refine le_trans (min_le_left _ _) ?_
      have : a - c = (b - c) - (b - a) := by ring
      rw [this, zmod_val_sub_of_le (le_of_not_ge h)]; omega
  omega

private lemma torusLinfDist_self {d L : ℕ} [NeZero L] (x : Torus d L) :
    torusLinfDist x x = 0 := by
  simp [torusLinfDist, zmodDist_self]

private lemma torusLinfDist_comm {d L : ℕ} [NeZero L] (x y : Torus d L) :
    torusLinfDist x y = torusLinfDist y x := by
  simp [torusLinfDist, zmodDist_comm]

private lemma torusLinfDist_eq_zero_iff {d L : ℕ} [NeZero L] (x y : Torus d L) :
    torusLinfDist x y = 0 ↔ x = y := by
  constructor
  · intro h
    ext j
    have hle : zmodDist (x j) (y j) ≤ 0 := h ▸ Finset.le_sup (f := fun i => zmodDist (x i) (y i)) (Finset.mem_univ j)
    exact (zmodDist_eq_zero_iff _ _).mp (Nat.eq_zero_of_le_zero hle)
  · rintro rfl; exact torusLinfDist_self x

private lemma torusLinfDist_add_right {d L : ℕ} [NeZero L] (x y t : Torus d L) :
    torusLinfDist (x + t) (y + t) = torusLinfDist x y := by
  simp [torusLinfDist, zmodDist_add_right]

private lemma torusLinfDist_sub_right {d L : ℕ} [NeZero L] (x y t : Torus d L) :
    torusLinfDist (x - t) (y - t) = torusLinfDist x y := by
  simp [torusLinfDist, zmodDist_sub_right]

private lemma torusLinfDist_triangle {d L : ℕ} [NeZero L] (x y z : Torus d L) :
    torusLinfDist x z ≤ torusLinfDist x y + torusLinfDist y z := by
  simp only [torusLinfDist]
  refine Finset.sup_le fun j _ => ?_
  calc zmodDist (x j) (z j) ≤ zmodDist (x j) (y j) + zmodDist (y j) (z j) :=
        zmodDist_triangle _ _ _
    _ ≤ (Finset.univ.sup fun i => zmodDist (x i) (y i)) +
        (Finset.univ.sup fun i => zmodDist (y i) (z i)) :=
        Nat.add_le_add (Finset.le_sup (f := fun i => zmodDist (x i) (y i)) (Finset.mem_univ j))
          (Finset.le_sup (f := fun i => zmodDist (y i) (z i)) (Finset.mem_univ j))

private lemma torusLinfDist_le_one_of_adj {d L : ℕ} [NeZero L] {x y : Torus d L}
    (h : torusAdj x y) : torusLinfDist x y ≤ 1 := by
  rcases h with ⟨j, hneq, hstep⟩
  refine Finset.sup_le fun i _ => ?_
  by_cases hi : i = j
  · subst hi
    rcases hstep with h1 | h1
    · rw [zmodDist_comm, zmodDist]
      refine le_trans (min_le_left _ _) ?_
      rw [h1, add_sub_cancel_left]; exact zmod_val_one_le
    · rw [zmodDist]
      refine le_trans (min_le_left _ _) ?_
      rw [h1, add_sub_cancel_left]; exact zmod_val_one_le
  · rw [hneq i hi, zmodDist_self]; exact Nat.zero_le 1

private lemma distToComp_translate {d L : ℕ} [NeZero L] (O : Finset (Torus d L)) (τ x : Torus d L) :
    distToComp (O.image (· + τ)) x = distToComp O (x - τ) := by
  have hcomp : Finset.univ \ (O.image (· + τ)) = (Finset.univ \ O).image (· + τ) := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hz
      refine ⟨z - τ, ?_, sub_add_cancel z τ⟩
      intro hmem
      exact hz ⟨z - τ, hmem, sub_add_cancel z τ⟩
    · rintro ⟨w, hw, rfl⟩ ⟨u, hu, heq⟩
      exact hw (add_right_cancel heq ▸ hu)
  simp only [distToComp, hcomp]
  by_cases hne : (Finset.univ \ O).Nonempty
  · have hne' : ((Finset.univ \ O).image (· + τ)).Nonempty := hne.image _
    rw [dif_pos hne', dif_pos hne]
    congr 1
    ext k
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨y, hy, ?_⟩
      simpa [sub_eq_add_neg, add_assoc] using torusLinfDist_sub_right x (y + τ) τ
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y + τ, ⟨y, hy, rfl⟩, ?_⟩
      simpa [sub_eq_add_neg, add_assoc] using (torusLinfDist_sub_right x (y + τ) τ).symm
  · have hne' : ¬ ((Finset.univ \ O).image (· + τ)).Nonempty :=
      fun h' => hne (Finset.image_nonempty.mp h')
    rw [dif_neg hne', dif_neg hne]

private lemma distToComp_eq_zero_iff {d L : ℕ} [NeZero L] {O : Finset (Torus d L)}
    (hO : O ≠ Finset.univ) (x : Torus d L) :
    distToComp O x = 0 ↔ x ∉ O := by
  have hne : (Finset.univ \ O).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact hO (Finset.eq_univ_iff_forall.mpr fun z => h (Finset.mem_univ z))
  simp only [distToComp, dif_pos hne]
  constructor
  · intro h0
    have hmem : 0 ∈ (Finset.univ \ O).image (fun y => torusLinfDist x y) := h0 ▸ Finset.min'_mem _ _
    rcases Finset.mem_image.mp hmem with ⟨y, hy, hy0⟩
    have hxy : x = y := (torusLinfDist_eq_zero_iff x y).mp hy0
    subst hxy
    exact (Finset.mem_sdiff.mp hy).2
  · intro hx
    apply Nat.eq_zero_of_le_zero
    refine Finset.min'_le _ _ ?_
    exact Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩,
      torusLinfDist_self x⟩

private lemma distToComp_adj_le {d L : ℕ} [NeZero L] (O : Finset (Torus d L))
    {x y : Torus d L} (h : torusAdj x y) :
    distToComp O x ≤ distToComp O y + 1 := by
  simp only [distToComp]
  split_ifs with hne
  · have hmem := Finset.min'_mem ((Finset.univ \ O).image (fun z => torusLinfDist y z)) (hne.image _)
    rcases Finset.mem_image.mp hmem with ⟨z, hz, hz_eq⟩
    calc ((Finset.univ \ O).image (fun w => torusLinfDist x w)).min' (hne.image _)
        ≤ torusLinfDist x z := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hz)
      _ ≤ torusLinfDist x y + torusLinfDist y z := torusLinfDist_triangle x y z
      _ ≤ 1 + torusLinfDist y z := Nat.add_le_add_right (torusLinfDist_le_one_of_adj h) _
      _ = ((Finset.univ \ O).image (fun w => torusLinfDist y w)).min' (hne.image _) + 1 := by
          rw [hz_eq, Nat.add_comm]
  · omega

private def cubeOf {d : ℕ} (L s : ℕ) [NeZero L] (x : Torus d L) : Torus d (L / s) :=
  fun j => (((x j).val / s : ℕ) : ZMod (L / s))

private lemma cubeOf_val {d : ℕ} {L s : ℕ} [NeZero L] [NeZero (L / s)]
    (hs : 1 ≤ s) (hdiv : s ∣ L) (x : Torus d L) (j : Fin d) :
    (cubeOf L s x j).val = (x j).val / s := by
  have hlt : (x j).val / s < L / s := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    rw [Nat.div_mul_cancel hdiv]
    exact ZMod.val_lt (x j)
  exact ZMod.val_natCast_of_lt hlt

private lemma mem_cubeSites_iff {d : ℕ} {L s : ℕ} [NeZero L] [NeZero (L / s)]
    (hs : 1 ≤ s) (hdiv : s ∣ L) (q : Torus d (L / s)) (x : Torus d L) :
    x ∈ cubeSites L s q ↔ cubeOf L s x = q := by
  simp only [cubeSites, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
  refine forall_congr' fun j => ?_
  rw [← cubeOf_val hs hdiv x j]
  exact (ZMod.val_injective (L / s)).eq_iff

private lemma mem_unionCubes_iff {d : ℕ} {L s : ℕ} [NeZero L] [NeZero (L / s)]
    (hs : 1 ≤ s) (hdiv : s ∣ L) (Ocubes : Finset (Torus d (L / s))) (x : Torus d L) :
    x ∈ unionCubes L s Ocubes ↔ cubeOf L s x ∈ Ocubes := by
  simp only [unionCubes, Finset.mem_biUnion, mem_cubeSites_iff hs hdiv]
  constructor
  · rintro ⟨q, hq, rfl⟩; exact hq
  · intro h; exact ⟨cubeOf L s x, h, rfl⟩

private lemma unionCubes_univ {d : ℕ} {L s : ℕ} [NeZero L] [NeZero (L / s)]
    (hs : 1 ≤ s) (hdiv : s ∣ L) :
    unionCubes L s (Finset.univ : Finset (Torus d (L / s))) = Finset.univ := by
  ext x; simp [mem_unionCubes_iff hs hdiv]

private lemma unionCubes_empty {d : ℕ} {L s : ℕ} [NeZero L] [NeZero (L / s)] :
    unionCubes L s (∅ : Finset (Torus d (L / s))) = ∅ := by
  simp [unionCubes]

private lemma unionCubes_eq_univ_iff {d : ℕ} {L s : ℕ} [NeZero L] [NeZero (L / s)]
    (hs : 1 ≤ s) (hdiv : s ∣ L) (Ocubes : Finset (Torus d (L / s))) :
    unionCubes L s Ocubes = Finset.univ ↔ Ocubes = Finset.univ := by
  constructor
  · intro h
    ext q
    simp only [Finset.mem_univ, iff_true]
    let x : Torus d L := fun j => (((q j).val * s : ℕ) : ZMod L)
    have hx : cubeOf L s x = q := by
      ext j
      have hlt : (q j).val * s < L := by
        have hqlt : (q j).val < L / s := ZMod.val_lt (q j)
        calc (q j).val * s < (L / s) * s := Nat.mul_lt_mul_of_pos_right hqlt (by omega)
          _ = L := Nat.div_mul_cancel hdiv
      have hval : (x j).val = (q j).val * s := ZMod.val_natCast_of_lt hlt
      have hs0 : 0 < s := by omega
      simp only [cubeOf, hval, Nat.mul_div_cancel _ hs0, ZMod.natCast_zmod_val]
    have hmem : x ∈ unionCubes L s Ocubes := by rw [h]; exact Finset.mem_univ x
    rw [mem_unionCubes_iff hs hdiv, hx] at hmem
    exact hmem
  · rintro rfl; exact unionCubes_univ hs hdiv

private lemma shiftVectors_card {d L s : ℕ} [NeZero L] (hsL : s ≤ L) :
    (shiftVectors d L s).card = s ^ d := by
  rw [shiftVectors, Finset.card_image_of_injective]
  · simp [Fintype.card_fun]
  · intro v₁ v₂ h
    ext j
    have hj : ((v₁ j).val : ZMod L) = ((v₂ j).val : ZMod L) := congr_fun h j
    have h1 : ((v₁ j).val : ZMod L).val = (v₁ j).val :=
      ZMod.val_natCast_of_lt (lt_of_lt_of_le (v₁ j).isLt hsL)
    have h2 : ((v₂ j).val : ZMod L).val = (v₂ j).val :=
      ZMod.val_natCast_of_lt (lt_of_lt_of_le (v₂ j).isLt hsL)
    rw [← h1, ← h2, hj]

private lemma zmod_div_dist_le_one {L s : ℕ} [NeZero L] [NeZero (L / s)]
    (hs : 1 ≤ s) (hdiv : s ∣ L) (h3s : 3 * s ≤ L) {a b : ZMod L} (hd : zmodDist a b ≤ s) :
    zmodDist (((a.val / s : ℕ) : ZMod (L / s))) (((b.val / s : ℕ) : ZMod (L / s))) ≤ 1 := by
  have hAux : ∀ x y : ZMod L, (x - y).val ≤ s →
      zmodDist (((x.val / s : ℕ) : ZMod (L / s))) (((y.val / s : ℕ) : ZMod (L / s))) ≤ 1 := by
    intro x y hxy
    let k := (x - y).val
    have hk : k ≤ s := hxy
    have hx_eq : x = y + (k : ZMod L) := by
      have : (k : ZMod L) = x - y := ZMod.natCast_zmod_val (x - y)
      rw [this]; ring
    have hL_eq : L / s * s = L := Nat.div_mul_cancel hdiv
    have hm_pos : 1 ≤ L / s := Nat.div_pos (by omega) (by omega)
    by_cases hsum : y.val + k < L
    · have hxval : x.val = y.val + k := by
        have hcast : ((y.val + k : ℕ) : ZMod L) = x := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val, ← hx_eq]
        rw [← hcast, ZMod.val_natCast_of_lt hsum]
      have hlo : y.val / s ≤ x.val / s := by rw [hxval]; exact Nat.div_le_div_right (by omega)
      have hhi : x.val / s ≤ y.val / s + 1 := by
        rw [hxval]
        calc (y.val + k) / s ≤ (y.val + s) / s := Nat.div_le_div_right (by omega)
          _ = y.val / s + 1 := Nat.add_div_right _ (by omega)
      by_cases heq : x.val / s = y.val / s
      · rw [heq, zmodDist_self]; exact Nat.zero_le 1
      · have hsucc : x.val / s = y.val / s + 1 := by omega
        rw [hsucc, Nat.cast_add, Nat.cast_one, zmodDist]
        refine le_trans (min_le_left _ _) ?_
        rw [add_sub_cancel_left]; exact zmod_val_one_le
    · push_neg at hsum
      have hxval : x.val = y.val + k - L := by
        have hlt : y.val + k - L < L := by
          have := ZMod.val_lt y; omega
        have hcast : ((y.val + k - L : ℕ) : ZMod L) = x := by
          have h1 : ((y.val + k - L : ℕ) : ZMod L) + (L : ZMod L) = ((y.val + k : ℕ) : ZMod L) := by
            rw [← Nat.cast_add, Nat.sub_add_cancel hsum]
          rw [ZMod.natCast_self, add_zero, Nat.cast_add, ZMod.natCast_zmod_val] at h1
          rw [h1, ← hx_eq]
        rw [← hcast, ZMod.val_natCast_of_lt hlt]
      have hxd : x.val / s = 0 := by
        have : x.val < s := by have := ZMod.val_lt y; omega
        exact Nat.div_eq_of_lt this
      have hyd : y.val / s = L / s - 1 := by
        have h1 : (L / s - 1) * s ≤ y.val := by
          have : (L / s - 1) * s + s = L := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hm_pos, hL_eq]
          omega
        have h2 : y.val < L := ZMod.val_lt y
        have h3 : y.val / s < L / s := by rw [Nat.div_lt_iff_lt_mul (by omega), hL_eq]; exact h2
        have h4 : L / s - 1 ≤ y.val / s := by
          rw [Nat.le_div_iff_mul_le (by omega)]; exact h1
        omega
      rw [hxd, hyd, Nat.cast_zero, zmodDist]
      refine le_trans (min_le_left _ _) ?_
      have h1 : (0 : ZMod (L / s)) - ((L / s - 1 : ℕ) : ZMod (L / s)) = 1 := by
        have h0 : ((L / s - 1 : ℕ) : ZMod (L / s)) + 1 = 0 := by
          calc ((L / s - 1 : ℕ) : ZMod (L / s)) + 1
              = ((L / s - 1 : ℕ) : ZMod (L / s)) + ((1 : ℕ) : ZMod (L / s)) := by simp
            _ = ((L / s - 1 + 1 : ℕ) : ZMod (L / s)) := by rw [Nat.cast_add]
            _ = ((L / s : ℕ) : ZMod (L / s)) := by rw [Nat.sub_add_cancel hm_pos]
            _ = 0 := ZMod.natCast_self _
        linear_combination -h0
      rw [h1]; exact zmod_val_one_le
  rcases le_or_gt (a - b).val (b - a).val with h | h
  · exact hAux a b (by simpa [zmodDist, min_eq_left h] using hd)
  · rw [zmodDist_comm]
    exact hAux b a (by simpa [zmodDist, min_eq_right h.le] using hd)

private lemma zmod_mod_boundary_of_div_ne {L s k : ℕ} [NeZero L]
    (hs : 1 ≤ s) (hdiv : s ∣ L) (hk : k ≤ s) {a b : ZMod L}
    (hd : zmodDist a b ≤ k) (hne : a.val / s ≠ b.val / s) :
    a.val % s < k ∨ s - k ≤ a.val % s := by
  by_contra h
  push_neg at h
  obtain ⟨hlo, hhi⟩ := h
  have hL_eq : L / s * s = L := Nat.div_mul_cancel hdiv
  have hs0 : 0 < s := by omega
  have ha_eq : s * (a.val / s) + a.val % s = a.val := Nat.div_add_mod a.val s
  have hmod_lt : a.val % s < s := Nat.mod_lt _ hs0
  have hq_lt : a.val / s < L / s := by
    rw [Nat.div_lt_iff_lt_mul hs0, hL_eq]; exact ZMod.val_lt a
  rcases le_or_gt (a - b).val (b - a).val with hmin | hmin
  · have hle : (a - b).val ≤ k := by simpa [zmodDist, min_eq_left hmin] using hd
    have hle_a : (a - b).val ≤ a.val := by omega
    have hbval : b.val = a.val - (a - b).val := by
      conv_lhs => rw [show b = a - (a - b) by ring]
      exact zmod_val_sub_of_le hle_a
    have hdiv_eq : b.val / s = a.val / s := by
      have h1 : b.val = s * (a.val / s) + (a.val % s - (a - b).val) := by omega
      have h2 : a.val % s - (a - b).val < s := by omega
      rw [h1, Nat.mul_add_div hs0, Nat.div_eq_of_lt h2, add_zero]
    exact hne hdiv_eq.symm
  · have hle : (b - a).val ≤ k := by simpa [zmodDist, min_eq_right hmin.le] using hd
    have hsum_lt : a.val + (b - a).val < L := by
      have h1 : (a.val / s + 1) * s ≤ L := by
        calc (a.val / s + 1) * s ≤ (L / s) * s := Nat.mul_le_mul_right s hq_lt
          _ = L := hL_eq
      have h2 : a.val + (b - a).val < (a.val / s + 1) * s := by
        have hmul : (a.val / s + 1) * s = s * (a.val / s) + s := by ring
        omega
      omega
    have hbval : b.val = a.val + (b - a).val := by
      have hcast : ((a.val + (b - a).val : ℕ) : ZMod L) = b := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
      conv_lhs => rw [← hcast]
      exact ZMod.val_natCast_of_lt hsum_lt
    have hdiv_eq : b.val / s = a.val / s := by
      have h1 : b.val = s * (a.val / s) + (a.val % s + (b - a).val) := by omega
      have h2 : a.val % s + (b - a).val < s := by omega
      rw [h1, Nat.mul_add_div hs0, Nat.div_eq_of_lt h2, add_zero]
    exact hne hdiv_eq.symm

private lemma zmod_exact_dist_mod {L s k : ℕ} [NeZero L] [NeZero (L / s)]
    (hs : 1 ≤ s) (hdiv : s ∣ L) (h3s : 3 * s ≤ L) (hk1 : 1 ≤ k) (hk2 : 2 * k < s)
    {a b : ZMod L} (hd : zmodDist a b ≤ k) (hne : a.val / s ≠ b.val / s) :
    ∃ z : ZMod L, z.val / s = b.val / s ∧ zmodDist a z ≤ zmodDist a b ∧
      (zmodDist a z = k → a.val % s = k - 1 ∨ a.val % s = s - k) := by
  have hL_eq : L / s * s = L := Nat.div_mul_cancel hdiv
  have hs0 : 0 < s := by omega
  have ha_eq : s * (a.val / s) + a.val % s = a.val := Nat.div_add_mod a.val s
  have hmod_lt : a.val % s < s := Nat.mod_lt _ hs0
  have hm_pos : 1 ≤ L / s := Nat.div_pos (by omega) hs0
  have hq_lt : a.val / s < L / s := by
    rw [Nat.div_lt_iff_lt_mul hs0, hL_eq]; exact ZMod.val_lt a
  rcases le_or_gt (a - b).val (b - a).val with hmin | hmin
  · -- (a - b).val ≤ k: b is just below a
    have hle : (a - b).val ≤ k := by simpa [zmodDist, min_eq_left hmin] using hd
    have hd_eq : zmodDist a b = (a - b).val := by simp [zmodDist, min_eq_left hmin]
    have hr_lt : a.val % s < (a - b).val := by
      by_contra hge
      push_neg at hge
      have hbval : b.val = a.val - (a - b).val := by
        conv_lhs => rw [show b = a - (a - b) by ring]
        exact zmod_val_sub_of_le (by omega)
      have h1 : b.val = s * (a.val / s) + (a.val % s - (a - b).val) := by omega
      have h2 : a.val % s - (a - b).val < s := by omega
      have : b.val / s = a.val / s := by
        rw [h1, Nat.mul_add_div hs0, Nat.div_eq_of_lt h2, add_zero]
      exact hne this.symm
    let z : ZMod L := a - ((a.val % s + 1 : ℕ) : ZMod L)
    have hdist_az : zmodDist a z = a.val % s + 1 := by
      have hsub : a - z = ((a.val % s + 1 : ℕ) : ZMod L) := by simp [z]
      have hlt : a.val % s + 1 < L := by omega
      have hv1 : (a - z).val = a.val % s + 1 := by rw [hsub, ZMod.val_natCast_of_lt hlt]
      have hv2 : (z - a).val = L - (a.val % s + 1) := by
        have hlt2 : L - (a.val % s + 1) < L := by omega
        have hcast : ((L - (a.val % s + 1) : ℕ) : ZMod L) = z - a := by
          have : ((L - (a.val % s + 1) : ℕ) : ZMod L) + ((a.val % s + 1 : ℕ) : ZMod L) = 0 := by
            rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
          simp only [z]; linear_combination this
        rw [← hcast, ZMod.val_natCast_of_lt hlt2]
      simp only [zmodDist, hv1, hv2]; omega
    have hq_eq : z.val / s = b.val / s := by
      by_cases hqa : 0 < a.val / s
      · have hle_s : s ≤ s * (a.val / s) := Nat.le_mul_of_pos_right s hqa
        have hle_a : a.val % s + 1 ≤ a.val := by omega
        have hle_ab : (a - b).val ≤ a.val := by omega
        have hzval : z.val = a.val - (a.val % s + 1) := by
          have h1 : ((a.val % s + 1 : ℕ) : ZMod L).val = a.val % s + 1 :=
            ZMod.val_natCast_of_lt (by omega)
          exact (zmod_val_sub_of_le (by rw [h1]; exact hle_a)).trans (by rw [h1])
        have hbval : b.val = a.val - (a - b).val := by
          conv_lhs => rw [show b = a - (a - b) by ring]
          exact zmod_val_sub_of_le hle_ab
        have hmul_eq : s * (a.val / s - 1) + s = s * (a.val / s) := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hqa]
        have hz1 : z.val = s * (a.val / s - 1) + (s - 1) := by omega
        have hb1 : b.val = s * (a.val / s - 1) + (s + a.val % s - (a - b).val) := by omega
        have hlt1 : s - 1 < s := by omega
        have hlt2 : s + a.val % s - (a - b).val < s := by omega
        rw [hz1, hb1, Nat.mul_add_div hs0, Nat.mul_add_div hs0,
          Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]
      · have hqa0 : a.val / s = 0 := Nat.eq_zero_of_not_pos hqa
        have hav : a.val = a.val % s := by
          conv_lhs => rw [← ha_eq]
          rw [hqa0, mul_zero, zero_add]
        have hzval : z.val = L - 1 := by
          have hlt : L - 1 < L := by omega
          have hcast : ((L - 1 : ℕ) : ZMod L) = z := by
            have h0 : ((L - 1 : ℕ) : ZMod L) + 1 = 0 := by
              calc ((L - 1 : ℕ) : ZMod L) + 1
                  = ((L - 1 : ℕ) : ZMod L) + ((1 : ℕ) : ZMod L) := by simp
                _ = ((L - 1 + 1 : ℕ) : ZMod L) := by rw [Nat.cast_add]
                _ = (L : ZMod L) := by rw [Nat.sub_add_cancel (by omega)]
                _ = 0 := ZMod.natCast_self _
            have ha' : ((a.val % s : ℕ) : ZMod L) = a := by
              rw [← hav, ZMod.natCast_zmod_val]
            have hz' : z = a - (((a.val % s : ℕ) : ZMod L) + 1) := by
              simp only [z, Nat.cast_add, Nat.cast_one]
            rw [hz', ha']
            linear_combination h0
          conv_lhs => rw [← hcast]
          exact ZMod.val_natCast_of_lt hlt
        have hbval : b.val = L + a.val % s - (a - b).val := by
          have hlt : L + a.val % s - (a - b).val < L := by omega
          have hcast : ((L + a.val % s - (a - b).val : ℕ) : ZMod L) = b := by
            have h1 : ((L + a.val % s - (a - b).val : ℕ) : ZMod L) + (a - b) = a := by
              calc ((L + a.val % s - (a - b).val : ℕ) : ZMod L) + (a - b)
                  = ((L + a.val % s - (a - b).val : ℕ) : ZMod L) + ((a - b).val : ZMod L) := by
                    rw [ZMod.natCast_zmod_val]
                _ = ((L + a.val % s - (a - b).val + (a - b).val : ℕ) : ZMod L) := by
                    rw [Nat.cast_add]
                _ = ((L + a.val % s : ℕ) : ZMod L) := by rw [Nat.sub_add_cancel (by omega)]
                _ = (L : ZMod L) + ((a.val % s : ℕ) : ZMod L) := by rw [Nat.cast_add]
                _ = ((a.val % s : ℕ) : ZMod L) := by rw [ZMod.natCast_self, zero_add]
                _ = a := by rw [← hav, ZMod.natCast_zmod_val]
            linear_combination h1
          conv_lhs => rw [← hcast]
          exact ZMod.val_natCast_of_lt hlt
        have hmul_eq : s * (L / s - 1) + s = L := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hm_pos, mul_comm, hL_eq]
        have hz1 : z.val = s * (L / s - 1) + (s - 1) := by omega
        have hb1 : b.val = s * (L / s - 1) + (s + a.val % s - (a - b).val) := by omega
        have hlt1 : s - 1 < s := by omega
        have hlt2 : s + a.val % s - (a - b).val < s := by omega
        rw [hz1, hb1, Nat.mul_add_div hs0, Nat.mul_add_div hs0,
          Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]
    exact ⟨z, hq_eq, by omega, fun h => Or.inl (by omega)⟩
  · -- (b - a).val ≤ k: b is just above a
    have hle : (b - a).val ≤ k := by simpa [zmodDist, min_eq_right hmin.le] using hd
    have hd_eq : zmodDist a b = (b - a).val := by simp [zmodDist, min_eq_right hmin.le]
    have hr_ge : s ≤ a.val % s + (b - a).val := by
      by_contra hlt
      push_neg at hlt
      have hsum_lt : a.val + (b - a).val < L := by
        have h1 : (a.val / s + 1) * s ≤ L := by
          calc (a.val / s + 1) * s ≤ (L / s) * s := Nat.mul_le_mul_right s hq_lt
            _ = L := hL_eq
        have h2 : (a.val / s + 1) * s = s * (a.val / s) + s := by ring
        omega
      have hbval : b.val = a.val + (b - a).val := by
        have hcast : ((a.val + (b - a).val : ℕ) : ZMod L) = b := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
        conv_lhs => rw [← hcast]
        exact ZMod.val_natCast_of_lt hsum_lt
      have h1 : b.val = s * (a.val / s) + (a.val % s + (b - a).val) := by omega
      have : b.val / s = a.val / s := by
        rw [h1, Nat.mul_add_div hs0, Nat.div_eq_of_lt hlt, add_zero]
      exact hne this.symm
    let z : ZMod L := a + ((s - a.val % s : ℕ) : ZMod L)
    have hdist_az : zmodDist a z = s - a.val % s := by
      have hsub : z - a = ((s - a.val % s : ℕ) : ZMod L) := by simp [z]
      have hlt : s - a.val % s < L := by omega
      have hv1 : (z - a).val = s - a.val % s := by rw [hsub, ZMod.val_natCast_of_lt hlt]
      have hv2 : (a - z).val = L - (s - a.val % s) := by
        have hlt2 : L - (s - a.val % s) < L := by omega
        have hcast : ((L - (s - a.val % s) : ℕ) : ZMod L) = a - z := by
          have : ((L - (s - a.val % s) : ℕ) : ZMod L) + ((s - a.val % s : ℕ) : ZMod L) = 0 := by
            rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
          simp only [z]; linear_combination this
        rw [← hcast, ZMod.val_natCast_of_lt hlt2]
      simp only [zmodDist, hv1, hv2]; omega
    have hq_eq : z.val / s = b.val / s := by
      by_cases hlast : a.val / s + 1 < L / s
      · have hmul1 : (a.val / s + 1) * s = s * (a.val / s) + s := by ring
        have hmul2 : (a.val / s + 2) * s = s * (a.val / s) + 2 * s := by ring
        have hle_L2 : (a.val / s + 2) * s ≤ L := by
          calc (a.val / s + 2) * s ≤ (L / s) * s := Nat.mul_le_mul_right s hlast
            _ = L := hL_eq
        have hsum_z : a.val + (s - a.val % s) < L := by omega
        have hsum_b : a.val + (b - a).val < L := by omega
        have hzval : z.val = a.val + (s - a.val % s) := by
          have hcast : ((a.val + (s - a.val % s) : ℕ) : ZMod L) = z := by
            simp only [z]; rw [Nat.cast_add, ZMod.natCast_zmod_val]
          rw [← hcast, ZMod.val_natCast_of_lt hsum_z]
        have hbval : b.val = a.val + (b - a).val := by
          have hcast : ((a.val + (b - a).val : ℕ) : ZMod L) = b := by
            rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
          conv_lhs => rw [← hcast]
          exact ZMod.val_natCast_of_lt hsum_b
        have hz1 : z.val = s * (a.val / s + 1) + 0 := by
          have : s * (a.val / s + 1) = s * (a.val / s) + s := by ring
          omega
        have hb1 : b.val = s * (a.val / s + 1) + (a.val % s + (b - a).val - s) := by
          have : s * (a.val / s + 1) = s * (a.val / s) + s := by ring
          omega
        have hlt2 : a.val % s + (b - a).val - s < s := by omega
        rw [hz1, hb1, Nat.mul_add_div hs0, Nat.mul_add_div hs0,
          Nat.div_eq_of_lt hs0, Nat.div_eq_of_lt hlt2]
      · have hql : a.val / s + 1 = L / s := by omega
        have ha_hi : a.val + (s - a.val % s) = L := by
          have h1 : (a.val / s + 1) * s = L := by rw [hql, hL_eq]
          have h2 : (a.val / s + 1) * s = s * (a.val / s) + s := by ring
          omega
        have hz0 : z = 0 := by
          have hcast : ((a.val + (s - a.val % s) : ℕ) : ZMod L) = z := by
            simp only [z]; rw [Nat.cast_add, ZMod.natCast_zmod_val]
          rw [← hcast, ha_hi, ZMod.natCast_self]
        have hbval : b.val = a.val + (b - a).val - L := by
          have hge : L ≤ a.val + (b - a).val := by omega
          have hlt : a.val + (b - a).val - L < L := by
            have := ZMod.val_lt a; omega
          have hcast : ((a.val + (b - a).val - L : ℕ) : ZMod L) = b := by
            have h1 : ((a.val + (b - a).val - L : ℕ) : ZMod L) + (L : ZMod L) =
                ((a.val + (b - a).val : ℕ) : ZMod L) := by
              rw [← Nat.cast_add, Nat.sub_add_cancel hge]
            rw [ZMod.natCast_self, add_zero, Nat.cast_add, ZMod.natCast_zmod_val,
              ZMod.natCast_zmod_val] at h1
            rw [h1]; ring
          conv_lhs => rw [← hcast]
          exact ZMod.val_natCast_of_lt hlt
        have hblt : b.val < s := by
          have : a.val < L := ZMod.val_lt a; omega
        rw [hz0, ZMod.val_zero, Nat.zero_div, Nat.div_eq_of_lt hblt]
    exact ⟨z, hq_eq, by omega, fun h => Or.inr (by omega)⟩

private lemma bdryCard_translate {d L : ℕ} [NeZero L] (O : Finset (Torus d L)) (τ : Torus d L) :
    bdryCard (O.image (· + τ)) = bdryCard O := by
  simp only [bdryCard]
  refine Finset.card_bij (fun p _ => (p.1 - τ, p.2 - τ)) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, hp1, hp2, hp3⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      ?_, ?_, (torusAdj_sub_iff p.1 p.2 τ).mpr hp3⟩
    · intro hmem; exact hp1 (Finset.mem_image.mpr ⟨p.1 - τ, hmem, sub_add_cancel p.1 τ⟩)
    · rcases Finset.mem_image.mp hp2 with ⟨u, hu, hu_eq⟩
      have : u = p.2 - τ := by rw [← hu_eq, add_sub_cancel_right]
      exact this ▸ hu
  · intro p₁ _ p₂ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (sub_left_inj.mp heq.1) (sub_left_inj.mp heq.2)
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, hp1, hp2, hp3⟩
    refine ⟨(p.1 + τ, p.2 + τ), ?_, by simp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      ?_, Finset.mem_image_of_mem _ hp2, (torusAdj_add_iff p.1 p.2 τ).mpr hp3⟩
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨u, hu, hu_eq⟩
    exact hp1 (add_right_cancel hu_eq ▸ hu)

private lemma card_cubeSites_mod_in {d L s : ℕ} [NeZero L] [NeZero (L / s)]
    (hs : 1 ≤ s) (hdiv : s ∣ L) (q : Torus d (L / s)) (j : Fin d) (S : Finset ℕ) :
    ((cubeSites L s q).filter fun x => (x j).val % s ∈ S).card ≤ S.card * s ^ (d - 1) := by
  have hs0 : 0 < s := by omega
  let f : Torus d L → ℕ × ({i : Fin d // i ≠ j} → Fin s) := fun x =>
    ((x j).val % s, fun i => ⟨(x i.1).val % s, Nat.mod_lt _ hs0⟩)
  let T : Finset (ℕ × ({i : Fin d // i ≠ j} → Fin s)) := S ×ˢ Finset.univ
  have hmaps : Set.MapsTo f ((cubeSites L s q).filter fun x => (x j).val % s ∈ S) T := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter] at hx ⊢
    exact Finset.mem_product.mpr ⟨hx.2, Finset.mem_univ _⟩
  have hinj : Set.InjOn f ((cubeSites L s q).filter fun x => (x j).val % s ∈ S) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hq1 : cubeOf L s x₁ = q := (mem_cubeSites_iff hs hdiv q x₁).mp (Finset.mem_filter.mp hx₁).1
    have hq2 : cubeOf L s x₂ = q := (mem_cubeSites_iff hs hdiv q x₂).mp (Finset.mem_filter.mp hx₂).1
    ext i
    have hdiv_eq : (x₁ i).val / s = (x₂ i).val / s := by
      rw [← cubeOf_val hs hdiv x₁ i, ← cubeOf_val hs hdiv x₂ i, hq1, hq2]
    have hmod_eq : (x₁ i).val % s = (x₂ i).val % s := by
      by_cases hi : i = j
      · subst hi
        exact congr_arg Prod.fst heq
      · exact congr_arg Fin.val (congr_fun (congr_arg Prod.snd heq) ⟨i, hi⟩)
    have hval_eq : (x₁ i).val = (x₂ i).val := by
      rw [← Nat.div_add_mod (x₁ i).val s, ← Nat.div_add_mod (x₂ i).val s, hdiv_eq, hmod_eq]
    exact ZMod.val_injective L hval_eq
  calc ((cubeSites L s q).filter fun x => (x j).val % s ∈ S).card
      ≤ T.card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = S.card * Fintype.card ({i : Fin d // i ≠ j} → Fin s) := by
        rw [Finset.card_product, Finset.card_univ]
    _ = S.card * s ^ (d - 1) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_unique]

private lemma bdryCard_unionCubes_le {d L s : ℕ} [NeZero L] [NeZero (L / s)]
    (hs : 1 ≤ s) (hdiv : s ∣ L) (h3s : 3 * s ≤ L) (Ocubes : Finset (Torus d (L / s))) :
    bdryCard (unionCubes L s Ocubes) ≤ 4 * d * s ^ (d - 1) * (boundaryCubes Ocubes).card := by
  let O := unionCubes L s Ocubes
  let QO := boundaryCubes Ocubes
  let B := (Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
    p.1 ∉ O ∧ p.2 ∈ O ∧ torusAdj p.1 p.2
  let Sbdry (q : Torus d (L / s)) (j : Fin d) : Finset (Torus d L) :=
    (cubeSites L s q).filter fun v => (v j).val % s ∈ ({0, s - 1} : Finset ℕ)
  let Cover : Finset (Torus d L × Torus d L) :=
    QO.biUnion fun q => Finset.univ.biUnion fun j : Fin d =>
      (Sbdry q j).biUnion fun v =>
        {(Function.update v j (v j + 1), v), (Function.update v j (v j - 1), v)}
  have hsub : B ⊆ Cover := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, huO, hvO, hadj⟩
    have hqv : cubeOf L s p.2 ∈ Ocubes := (mem_unionCubes_iff hs hdiv Ocubes p.2).mp hvO
    have hqu : cubeOf L s p.1 ∉ Ocubes := fun h => huO ((mem_unionCubes_iff hs hdiv Ocubes p.1).mpr h)
    have hdist_q : torusLinfDist (cubeOf L s p.2) (cubeOf L s p.1) ≤ 1 := by
      refine Finset.sup_le fun i _ => ?_
      have h1 : zmodDist (p.2 i) (p.1 i) ≤ 1 := by
        have := torusLinfDist_le_one_of_adj (torusAdj_symm hadj)
        exact le_trans (Finset.le_sup (f := fun k => zmodDist (p.2 k) (p.1 k)) (Finset.mem_univ i)) this
      exact zmod_div_dist_le_one hs hdiv h3s (le_trans h1 hs)
    have hqv_QO : cubeOf L s p.2 ∈ QO := by
      simp only [QO, boundaryCubes, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨cubeOf L s p.2, hqv, by simp [torusLinfDist_self]⟩,
        ⟨cubeOf L s p.1, hqu, le_trans hdist_q (by omega)⟩⟩
    rcases hadj with ⟨j, hneq, hstep⟩
    have hdiv_ne : (p.2 j).val / s ≠ (p.1 j).val / s := by
      intro heq
      apply hqu
      have : cubeOf L s p.1 = cubeOf L s p.2 := by
        ext i
        by_cases hi : i = j
        · subst hi; simp [cubeOf, heq]
        · simp [cubeOf, hneq i hi]
      rwa [this]
    have h1j : zmodDist (p.2 j) (p.1 j) ≤ 1 := by
      have := torusLinfDist_le_one_of_adj (torusAdj_symm ⟨j, hneq, hstep⟩)
      exact le_trans (Finset.le_sup (f := fun k => zmodDist (p.2 k) (p.1 k)) (Finset.mem_univ j)) this
    have hmod := zmod_mod_boundary_of_div_ne hs hdiv hs h1j hdiv_ne
    have hmod_lt : (p.2 j).val % s < s := Nat.mod_lt _ (by omega)
    have hv_S : p.2 ∈ Sbdry (cubeOf L s p.2) j := by
      simp only [Sbdry, Finset.mem_filter, mem_cubeSites_iff hs hdiv, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      omega
    simp only [Cover, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨cubeOf L s p.2, hqv_QO, j, p.2, hv_S, ?_⟩
    rcases hstep with h | h
    · right
      refine Prod.ext ?_ rfl
      ext i; by_cases hi : i = j
      · subst hi; simp [eq_sub_of_add_eq h.symm]
      · simp [hi, hneq i hi]
    · left
      refine Prod.ext ?_ rfl
      ext i; by_cases hi : i = j
      · subst hi; simp [h]
      · simp [hi, hneq i hi]
  calc bdryCard O = B.card := rfl
    _ ≤ Cover.card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ QO, ∑ j : Fin d, ∑ _v ∈ Sbdry q j, 2 := by
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun q _ => ?_)
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun j _ => ?_)
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun v _ => ?_)
        exact Finset.card_insert_le _ _
    _ ≤ ∑ _q ∈ QO, ∑ _j : Fin d, (2 * s ^ (d - 1)) * 2 := by
        refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun j _ => ?_
        rw [Finset.sum_const, smul_eq_mul]
        have hS := card_cubeSites_mod_in hs hdiv q j ({0, s - 1} : Finset ℕ)
        have h2 : ({0, s - 1} : Finset ℕ).card ≤ 2 := Finset.card_insert_le _ _
        have hS' : (Sbdry q j).card ≤ 2 * s ^ (d - 1) :=
          le_trans hS (Nat.mul_le_mul_right _ h2)
        exact Nat.mul_le_mul_right 2 hS'
    _ = 4 * d * s ^ (d - 1) * QO.card := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

private lemma cubeOf_mem_boundaryCubes_of_distToComp {d L s m : ℕ} [NeZero L] [NeZero (L / s)]
    (hs : 1 ≤ s) (hdiv : s ∣ L) (h3s : 3 * s ≤ L) (hm : m ≤ s)
    (Ocubes : Finset (Torus d (L / s))) {τ x : Torus d L}
    (hτ : τ ∈ shiftVectors d L s)
    (hpos : 0 < distToComp ((unionCubes L s Ocubes).image (· + τ)) x)
    (hle : distToComp ((unionCubes L s Ocubes).image (· + τ)) x ≤ m) :
    cubeOf L s x ∈ boundaryCubes Ocubes := by
  let O := unionCubes L s Ocubes
  let Oτ := O.image (· + τ)
  change 0 < distToComp Oτ x at hpos
  change distToComp Oτ x ≤ m at hle
  have hOτ_ne : Oτ ≠ Finset.univ := by
    intro h
    have hdist : distToComp Oτ x = L := by simp [distToComp, h]
    omega
  have hτ_dist : ∀ z : Torus d L, torusLinfDist z (z - τ) ≤ s := by
    intro z
    simp only [shiftVectors, Finset.mem_image, Finset.mem_univ, true_and] at hτ
    rcases hτ with ⟨v, rfl⟩
    refine Finset.sup_le fun j _ => ?_
    rw [zmodDist]
    refine le_trans (min_le_left _ _) ?_
    simp only [Pi.sub_apply, sub_sub_cancel]
    have hlt : (v j).val < L := lt_of_lt_of_le (v j).isLt (by omega)
    rw [ZMod.val_natCast_of_lt hlt]
    exact le_of_lt (v j).isLt
  have hcube_step : ∀ u v : Torus d L, torusLinfDist u v ≤ s →
      torusLinfDist (cubeOf L s u) (cubeOf L s v) ≤ 1 := by
    intro u v huv
    refine Finset.sup_le fun j _ => ?_
    have hj : zmodDist (u j) (v j) ≤ s :=
      le_trans (Finset.le_sup (f := fun i => zmodDist (u i) (v i)) (Finset.mem_univ j)) huv
    exact zmod_div_dist_le_one hs hdiv h3s hj
  -- 1. x ∈ Oτ so x - τ ∈ O, hence cubeOf (x - τ) ∈ Ocubes at distance ≤ 1
  have hx_mem : x ∈ Oτ := by
    by_contra hnot
    have := (distToComp_eq_zero_iff hOτ_ne x).mpr hnot
    omega
  have hxm_mem : x - τ ∈ O := by
    rcases Finset.mem_image.mp hx_mem with ⟨u, hu, hu_eq⟩
    have : u = x - τ := by rw [← hu_eq, add_sub_cancel_right]
    exact this ▸ hu
  have hq1 : cubeOf L s (x - τ) ∈ Ocubes := (mem_unionCubes_iff hs hdiv Ocubes _).mp hxm_mem
  have hd1 : torusLinfDist (cubeOf L s x) (cubeOf L s (x - τ)) ≤ 2 :=
    le_trans (hcube_step x (x - τ) (hτ_dist x)) (by omega)
  -- 2. ∃ y ∉ Oτ with torusLinfDist x y ≤ m ≤ s, so y - τ ∉ O, cubeOf (y - τ) ∉ Ocubes at dist ≤ 2
  have hne : (Finset.univ \ Oτ).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact hOτ_ne (Finset.eq_univ_iff_forall.mpr fun z => h (Finset.mem_univ z))
  have hmin_mem := Finset.min'_mem ((Finset.univ \ Oτ).image (fun y => torusLinfDist x y))
    (hne.image _)
  rcases Finset.mem_image.mp hmin_mem with ⟨y, hy, hy_eq⟩
  have hy_not : y ∉ Oτ := (Finset.mem_sdiff.mp hy).2
  have hxy : torusLinfDist x y ≤ s := by
    have : torusLinfDist x y = distToComp Oτ x := by simp [distToComp, dif_pos hne, hy_eq]
    omega
  have hym_not : y - τ ∉ O := fun h => hy_not (Finset.mem_image.mpr ⟨y - τ, h, sub_add_cancel y τ⟩)
  have hq2 : cubeOf L s (y - τ) ∉ Ocubes := fun h =>
    hym_not ((mem_unionCubes_iff hs hdiv Ocubes _).mpr h)
  have hd2 : torusLinfDist (cubeOf L s x) (cubeOf L s (y - τ)) ≤ 2 := by
    calc torusLinfDist (cubeOf L s x) (cubeOf L s (y - τ))
        ≤ torusLinfDist (cubeOf L s x) (cubeOf L s y) +
            torusLinfDist (cubeOf L s y) (cubeOf L s (y - τ)) := torusLinfDist_triangle _ _ _
      _ ≤ 1 + 1 := Nat.add_le_add (hcube_step x y hxy) (hcube_step y (y - τ) (hτ_dist y))
      _ = 2 := rfl
  simp only [boundaryCubes, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨⟨cubeOf L s (x - τ), hq1, hd1⟩, ⟨cubeOf L s (y - τ), hq2, hd2⟩⟩

private lemma exists_coord_mod_of_distToComp_le {d L s m : ℕ} [NeZero L] [NeZero (L / s)]
    (hs : 1 ≤ s) (hdiv : s ∣ L) (h3s : 3 * s ≤ L) (hm : m ≤ s)
    (Ocubes : Finset (Torus d (L / s))) {u : Torus d L}
    (hpos : 0 < distToComp (unionCubes L s Ocubes) u)
    (hle : distToComp (unionCubes L s Ocubes) u ≤ m) :
    cubeOf L s u ∈ boundaryCubes Ocubes ∧
      ∃ j : Fin d, (u j).val % s < m ∨ s - m ≤ (u j).val % s := by
  let O := unionCubes L s Ocubes
  change 0 < distToComp O u at hpos
  change distToComp O u ≤ m at hle
  have hO_ne : O ≠ Finset.univ := by
    intro h
    have : distToComp O u = L := by simp [distToComp, h]
    omega
  have hne : (Finset.univ \ O).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact hO_ne (Finset.eq_univ_iff_forall.mpr fun z => h (Finset.mem_univ z))
  have hu_mem : u ∈ O := by
    by_contra hnot
    have := (distToComp_eq_zero_iff hO_ne u).mpr hnot
    omega
  have hmin_mem := Finset.min'_mem ((Finset.univ \ O).image (fun y => torusLinfDist u y))
    (hne.image _)
  rcases Finset.mem_image.mp hmin_mem with ⟨y, hy, hy_eq⟩
  have hy_not : y ∉ O := (Finset.mem_sdiff.mp hy).2
  have huy : torusLinfDist u y ≤ m := by
    have : torusLinfDist u y = distToComp O u := by simp [distToComp, dif_pos hne, hy_eq]
    omega
  have hqu : cubeOf L s u ∈ Ocubes := (mem_unionCubes_iff hs hdiv Ocubes u).mp hu_mem
  have hqy : cubeOf L s y ∉ Ocubes := fun h => hy_not ((mem_unionCubes_iff hs hdiv Ocubes y).mpr h)
  have hq_dist : torusLinfDist (cubeOf L s u) (cubeOf L s y) ≤ 1 := by
    refine Finset.sup_le fun i _ => ?_
    have hi : zmodDist (u i) (y i) ≤ m :=
      le_trans (Finset.le_sup (f := fun k => zmodDist (u k) (y k)) (Finset.mem_univ i)) huy
    exact zmod_div_dist_le_one hs hdiv h3s (le_trans hi hm)
  have hqu_QO : cubeOf L s u ∈ boundaryCubes Ocubes := by
    simp only [boundaryCubes, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨cubeOf L s u, hqu, by simp [torusLinfDist_self]⟩,
      ⟨cubeOf L s y, hqy, le_trans hq_dist (by omega)⟩⟩
  have hq_ne : cubeOf L s u ≠ cubeOf L s y := fun h => hqy (h ▸ hqu)
  have hex : ∃ j : Fin d, (u j).val / s ≠ (y j).val / s := by
    by_contra hall
    push_neg at hall
    apply hq_ne
    ext j; simp [cubeOf, hall j]
  rcases hex with ⟨j, hj⟩
  have hdist_j : zmodDist (u j) (y j) ≤ m :=
    le_trans (Finset.le_sup (f := fun k => zmodDist (u k) (y k)) (Finset.mem_univ j)) huy
  exact ⟨hqu_QO, j, zmod_mod_boundary_of_div_ne hs hdiv hm hdist_j hj⟩

private lemma exists_coord_mod_of_distToComp_eq {d L s m : ℕ} [NeZero L] [NeZero (L / s)]
    (hs : 1 ≤ s) (hdiv : s ∣ L) (h3s : 3 * s ≤ L) (hm1 : 1 ≤ m) (hm2 : 2 * m < s)
    (Ocubes : Finset (Torus d (L / s))) {u : Torus d L}
    (heq : distToComp (unionCubes L s Ocubes) u = m) :
    cubeOf L s u ∈ boundaryCubes Ocubes ∧
      ∃ j : Fin d, (u j).val % s = m - 1 ∨ (u j).val % s = s - m := by
  let O := unionCubes L s Ocubes
  have hqu_QO : cubeOf L s u ∈ boundaryCubes Ocubes :=
    (exists_coord_mod_of_distToComp_le (m := m) hs hdiv h3s (by omega) Ocubes (by omega) (by omega)).1
  change distToComp O u = m at heq
  have hO_ne : O ≠ Finset.univ := by
    intro h
    have : distToComp O u = L := by simp [distToComp, h]
    omega
  have hne : (Finset.univ \ O).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact hO_ne (Finset.eq_univ_iff_forall.mpr fun z => h (Finset.mem_univ z))
  have hmin_mem := Finset.min'_mem ((Finset.univ \ O).image (fun y => torusLinfDist u y))
    (hne.image _)
  rcases Finset.mem_image.mp hmin_mem with ⟨y, hy, hy_eq⟩
  have hy_not : y ∉ O := (Finset.mem_sdiff.mp hy).2
  have huy : torusLinfDist u y = m := by
    have : torusLinfDist u y = distToComp O u := by simp [distToComp, dif_pos hne, hy_eq]
    omega
  have hqy : cubeOf L s y ∉ Ocubes := fun h => hy_not ((mem_unionCubes_iff hs hdiv Ocubes y).mpr h)
  -- For each coordinate i, replace y i by closest element z i in cube of y i
  have hex_z : ∀ i : Fin d, ∃ zi : ZMod L,
      zi.val / s = (y i).val / s ∧ zmodDist (u i) zi ≤ zmodDist (u i) (y i) ∧
      (zmodDist (u i) zi = m → (u i).val % s = m - 1 ∨ (u i).val % s = s - m) := by
    intro i
    by_cases hdiv_eq : (u i).val / s = (y i).val / s
    · refine ⟨u i, hdiv_eq, by simp [zmodDist_self], fun h => ?_⟩
      rw [zmodDist_self] at h; omega
    · have hi : zmodDist (u i) (y i) ≤ m := by
        rw [← huy]
        exact Finset.le_sup (f := fun k => zmodDist (u k) (y k)) (Finset.mem_univ i)
      exact zmod_exact_dist_mod hs hdiv h3s hm1 hm2 hi hdiv_eq
  choose z hz_div hz_le hz_mod using hex_z
  have hz_cube : cubeOf L s z = cubeOf L s y := by ext i; simp [cubeOf, hz_div i]
  have hz_not : z ∉ O := fun h => hqy (hz_cube ▸ (mem_unionCubes_iff hs hdiv Ocubes z).mp h)
  have hm_le_z : m ≤ torusLinfDist u z := by
    rw [← heq]
    simp only [distToComp, dif_pos hne]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz_not⟩))
  have hz_le_m : torusLinfDist u z ≤ m := by
    rw [← huy]
    exact Finset.sup_le fun i _ => le_trans (hz_le i)
      (Finset.le_sup (f := fun k => zmodDist (u k) (y k)) (Finset.mem_univ i))
  have hz_eq_m : torusLinfDist u z = m := le_antisymm hz_le_m hm_le_z
  -- Since sup_i zmodDist (u i) (z i) = m ≥ 1, some coordinate achieves m
  have hex_j : ∃ j : Fin d, zmodDist (u j) (z j) = m := by
    by_contra hall
    push_neg at hall
    have hlt : torusLinfDist u z < m := by
      have hle' : torusLinfDist u z ≤ m - 1 := Finset.sup_le fun i _ => by
        have hle_i : zmodDist (u i) (z i) ≤ m :=
          le_trans (Finset.le_sup (f := fun k => zmodDist (u k) (z k)) (Finset.mem_univ i)) hz_le_m
        have hne_i := hall i
        omega
      omega
    omega
  rcases hex_j with ⟨j, hj⟩
  exact ⟨hqu_QO, j, hz_mod j hj⟩

private lemma card_distToComp_le {d L s m : ℕ} [NeZero L] [NeZero (L / s)]
    (hs : 1 ≤ s) (hdiv : s ∣ L) (h3s : 3 * s ≤ L) (hm : m ≤ s)
    (Ocubes : Finset (Torus d (L / s))) (τ : Torus d L) :
    (Finset.univ.filter fun x : Torus d L =>
      0 < distToComp ((unionCubes L s Ocubes).image (· + τ)) x ∧
      distToComp ((unionCubes L s Ocubes).image (· + τ)) x ≤ m).card ≤
      2 * d * m * s ^ (d - 1) * (boundaryCubes Ocubes).card := by
  let O := unionCubes L s Ocubes
  let QO := boundaryCubes Ocubes
  -- Reindex by u = x - τ
  have hcard_eq : (Finset.univ.filter fun x : Torus d L =>
        0 < distToComp (O.image (· + τ)) x ∧ distToComp (O.image (· + τ)) x ≤ m).card =
      (Finset.univ.filter fun u : Torus d L =>
        0 < distToComp O u ∧ distToComp O u ≤ m).card := by
    refine Finset.card_bij (fun x _ => x - τ) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, distToComp_translate] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ h; exact sub_left_inj.mp h
    · intro u hu
      refine ⟨u + τ, ?_, add_sub_cancel_right u τ⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, distToComp_translate,
        add_sub_cancel_right] at hu ⊢
      exact hu
  rw [hcard_eq]
  let S : Finset ℕ := (Finset.range s).filter fun r => r < m ∨ s - m ≤ r
  have hS_card : S.card ≤ 2 * m := by
    let S₁ : Finset ℕ := (Finset.range s).filter fun r => r < m
    let S₂ : Finset ℕ := (Finset.range s).filter fun r => s - m ≤ r
    have hsub : S ⊆ S₁ ∪ S₂ := by
      intro r hr; simp only [S, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hr ⊢
      rcases hr.2 with h | h <;> [exact Or.inl ⟨hr.1, h⟩; exact Or.inr ⟨hr.1, h⟩]
    have h1 : S₁.card ≤ m := by
      calc S₁.card ≤ (Finset.range m).card := Finset.card_le_card fun r hr =>
            Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
        _ = m := Finset.card_range m
    have h2 : S₂.card ≤ m := by
      calc S₂.card ≤ (Finset.range m).card :=
            Finset.card_le_card_of_injOn (fun r : ℕ => r - (s - m))
              (fun r hr => by
                simp only [Finset.mem_coe, S₂, Finset.mem_filter, Finset.mem_range] at hr ⊢
                omega)
              (fun r₁ hr₁ r₂ hr₂ h => by
                simp only [Finset.mem_coe, S₂, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
                dsimp only at h; omega)
        _ = m := Finset.card_range m
    calc S.card ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
      _ ≤ S₁.card + S₂.card := Finset.card_union_le _ _
      _ ≤ 2 * m := by omega
  let Cover : Finset (Torus d L) :=
    QO.biUnion fun q => Finset.univ.biUnion fun j : Fin d =>
      (cubeSites L s q).filter fun u => (u j).val % s ∈ S
  have hsub : (Finset.univ.filter fun u : Torus d L =>
      0 < distToComp O u ∧ distToComp O u ≤ m) ⊆ Cover := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨hq, j, hj⟩ := exists_coord_mod_of_distToComp_le hs hdiv h3s hm Ocubes hu.1 hu.2
    simp only [Cover, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_cubeSites_iff hs hdiv, S, Finset.mem_range]
    exact ⟨cubeOf L s u, hq, j, rfl, Nat.mod_lt _ (by omega), hj⟩
  calc (Finset.univ.filter fun u : Torus d L => 0 < distToComp O u ∧ distToComp O u ≤ m).card
      ≤ Cover.card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ QO, ∑ j : Fin d, (S.card * s ^ (d - 1)) := by
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun q _ => ?_)
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun j _ => ?_)
        exact card_cubeSites_mod_in hs hdiv q j S
    _ ≤ ∑ _q ∈ QO, ∑ _j : Fin d, (2 * m * s ^ (d - 1)) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_right _ hS_card
    _ = 2 * d * m * s ^ (d - 1) * QO.card := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

private lemma card_distToComp_eq {d L s m : ℕ} [NeZero L] [NeZero (L / s)]
    (hs : 1 ≤ s) (hdiv : s ∣ L) (h3s : 3 * s ≤ L) (hm1 : 1 ≤ m) (hm2 : 2 * m < s)
    (Ocubes : Finset (Torus d (L / s))) (τ : Torus d L) :
    (Finset.univ.filter fun x : Torus d L =>
      distToComp ((unionCubes L s Ocubes).image (· + τ)) x = m).card ≤
      2 * d * s ^ (d - 1) * (boundaryCubes Ocubes).card := by
  let O := unionCubes L s Ocubes
  let QO := boundaryCubes Ocubes
  have hcard_eq : (Finset.univ.filter fun x : Torus d L =>
        distToComp (O.image (· + τ)) x = m).card =
      (Finset.univ.filter fun u : Torus d L => distToComp O u = m).card := by
    refine Finset.card_bij (fun x _ => x - τ) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, distToComp_translate] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ h; exact sub_left_inj.mp h
    · intro u hu
      refine ⟨u + τ, ?_, add_sub_cancel_right u τ⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, distToComp_translate,
        add_sub_cancel_right] at hu ⊢
      exact hu
  rw [hcard_eq]
  let S : Finset ℕ := {m - 1, s - m}
  have hS_card : S.card ≤ 2 := Finset.card_insert_le _ _
  let Cover : Finset (Torus d L) :=
    QO.biUnion fun q => Finset.univ.biUnion fun j : Fin d =>
      (cubeSites L s q).filter fun u => (u j).val % s ∈ S
  have hsub : (Finset.univ.filter fun u : Torus d L => distToComp O u = m) ⊆ Cover := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨hq, j, hj⟩ := exists_coord_mod_of_distToComp_eq hs hdiv h3s hm1 hm2 Ocubes hu
    simp only [Cover, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_cubeSites_iff hs hdiv, S, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨cubeOf L s u, hq, j, rfl, hj⟩
  calc (Finset.univ.filter fun u : Torus d L => distToComp O u = m).card
      ≤ Cover.card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ QO, ∑ j : Fin d, (S.card * s ^ (d - 1)) := by
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun q _ => ?_)
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun j _ => ?_)
        exact card_cubeSites_mod_in hs hdiv q j S
    _ ≤ ∑ _q ∈ QO, ∑ _j : Fin d, (2 * s ^ (d - 1)) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_right _ hS_card
    _ = 2 * d * s ^ (d - 1) * QO.card := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

private lemma card_shifts_mod_in {d L s : ℕ} [NeZero L]
    (hs : 1 ≤ s) (hdiv : s ∣ L) (hsL : s ≤ L) (x : Torus d L) (j : Fin d) (S : Finset ℕ) :
    ((shiftVectors d L s).filter fun τ => ((x - τ) j).val % s ∈ S).card ≤ S.card * s ^ (d - 1) := by
  let g : (Fin d → Fin s) → Torus d L := fun v i => ((v i).val : ZMod L)
  let V : Finset (Fin d → Fin s) := Finset.univ.filter fun v => ((x - g v) j).val % s ∈ S
  have hsub : ((shiftVectors d L s).filter fun τ => ((x - τ) j).val % s ∈ S) ⊆ V.image g := by
    intro τ hτ
    simp only [Finset.mem_filter, shiftVectors, Finset.mem_image, Finset.mem_univ, true_and] at hτ
    rcases hτ with ⟨⟨v, rfl⟩, hv⟩
    exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩
  let h : (Fin d → Fin s) → ℕ × ({i : Fin d // i ≠ j} → Fin s) := fun v =>
    (((x - g v) j).val % s, fun i => v i.1)
  have hinj : Set.InjOn h V := by
    intro v₁ _ v₂ _ heq
    ext i
    by_cases hi : i = j
    · subst i
      have hmod : ((x j - ((v₁ j).val : ZMod L)).val) % s =
          ((x j - ((v₂ j).val : ZMod L)).val) % s :=
        congr_arg Prod.fst heq
      set a := (x j - ((v₁ j).val : ZMod L)).val
      set b := (x j - ((v₂ j).val : ZMod L)).val
      have hcast : (((v₁ j).val + a : ℕ) : ZMod L) = (((v₂ j).val + b : ℕ) : ZMod L) := by
        simp only [Nat.cast_add, a, b, ZMod.natCast_zmod_val]; ring
      have hmodL : ((v₁ j).val + a) % L = ((v₂ j).val + b) % L :=
        (ZMod.natCast_eq_natCast_iff' _ _ L).mp hcast
      have hmods : ((v₁ j).val + a) % s = ((v₂ j).val + b) % s := by
        rw [← Nat.mod_mod_of_dvd ((v₁ j).val + a) hdiv, hmodL,
          Nat.mod_mod_of_dvd ((v₂ j).val + b) hdiv]
      have h1 := (v₁ j).isLt
      have h2 := (v₂ j).isLt
      have hadd1 : ((v₁ j).val + a) % s = ((v₁ j).val + a % s) % s := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt h1]
      have hadd2 : ((v₂ j).val + b) % s = ((v₂ j).val + b % s) % s := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt h2]
      rw [hadd1, hadd2, hmod] at hmods
      have hbm : b % s < s := Nat.mod_lt b (by omega)
      by_cases hc1 : (v₁ j).val + b % s < s <;> by_cases hc2 : (v₂ j).val + b % s < s
      · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hmods; omega
      · have hge2 : s ≤ (v₂ j).val + b % s := by omega
        have hlt2 : (v₂ j).val + b % s - s < s := by omega
        rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hlt2] at hmods; omega
      · have hge1 : s ≤ (v₁ j).val + b % s := by omega
        have hlt1 : (v₁ j).val + b % s - s < s := by omega
        rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hc2] at hmods; omega
      · have hge1 : s ≤ (v₁ j).val + b % s := by omega
        have hlt1 : (v₁ j).val + b % s - s < s := by omega
        have hge2 : s ≤ (v₂ j).val + b % s := by omega
        have hlt2 : (v₂ j).val + b % s - s < s := by omega
        rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hlt1,
          Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hlt2] at hmods; omega
    · exact congr_arg Fin.val (congr_fun (congr_arg Prod.snd heq) ⟨i, hi⟩)
  calc ((shiftVectors d L s).filter fun τ => ((x - τ) j).val % s ∈ S).card
      ≤ (V.image g).card := Finset.card_le_card hsub
    _ ≤ V.card := Finset.card_image_le
    _ ≤ (S ×ˢ (Finset.univ : Finset ({i : Fin d // i ≠ j} → Fin s))).card :=
        Finset.card_le_card_of_injOn h
          (fun v hv => by
            simp only [Finset.mem_coe, V, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            exact Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩)
          hinj
    _ = S.card * s ^ (d - 1) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

private lemma card_shifts_distToComp_le {d L s m : ℕ} [NeZero L] [NeZero (L / s)]
    (hs : 1 ≤ s) (hdiv : s ∣ L) (h3s : 3 * s ≤ L) (hm : m ≤ s)
    (Ocubes : Finset (Torus d (L / s))) (x : Torus d L) :
    ((shiftVectors d L s).filter fun τ =>
      0 < distToComp ((unionCubes L s Ocubes).image (· + τ)) x ∧
      distToComp ((unionCubes L s Ocubes).image (· + τ)) x ≤ m).card ≤
      2 * d * m * s ^ (d - 1) := by
  let S : Finset ℕ := (Finset.range s).filter fun r => r < m ∨ s - m ≤ r
  have hS_card : S.card ≤ 2 * m := by
    let S₁ : Finset ℕ := (Finset.range s).filter fun r => r < m
    let S₂ : Finset ℕ := (Finset.range s).filter fun r => s - m ≤ r
    have hsub : S ⊆ S₁ ∪ S₂ := by
      intro r hr; simp only [S, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hr ⊢
      rcases hr.2 with h | h <;> [exact Or.inl ⟨hr.1, h⟩; exact Or.inr ⟨hr.1, h⟩]
    have h1 : S₁.card ≤ m := by
      calc S₁.card ≤ (Finset.range m).card := Finset.card_le_card fun r hr =>
            Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
        _ = m := Finset.card_range m
    have h2 : S₂.card ≤ m := by
      calc S₂.card ≤ (Finset.range m).card :=
            Finset.card_le_card_of_injOn (fun r : ℕ => r - (s - m))
              (fun r hr => by
                simp only [Finset.mem_coe, S₂, Finset.mem_filter, Finset.mem_range] at hr ⊢
                omega)
              (fun r₁ hr₁ r₂ hr₂ h => by
                simp only [Finset.mem_coe, S₂, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
                dsimp only at h; omega)
        _ = m := Finset.card_range m
    calc S.card ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
      _ ≤ S₁.card + S₂.card := Finset.card_union_le _ _
      _ ≤ 2 * m := by omega
  have hsub : ((shiftVectors d L s).filter fun τ =>
      0 < distToComp ((unionCubes L s Ocubes).image (· + τ)) x ∧
      distToComp ((unionCubes L s Ocubes).image (· + τ)) x ≤ m) ⊆
      Finset.univ.biUnion fun j : Fin d =>
        (shiftVectors d L s).filter fun τ => ((x - τ) j).val % s ∈ S := by
    intro τ hτ
    simp only [Finset.mem_filter, distToComp_translate] at hτ
    obtain ⟨_, j, hj⟩ := exists_coord_mod_of_distToComp_le hs hdiv h3s hm Ocubes hτ.2.1 hτ.2.2
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, S, Finset.mem_range]
    exact ⟨j, hτ.1, Nat.mod_lt _ (by omega), hj⟩
  calc ((shiftVectors d L s).filter fun τ =>
          0 < distToComp ((unionCubes L s Ocubes).image (· + τ)) x ∧
          distToComp ((unionCubes L s Ocubes).image (· + τ)) x ≤ m).card
      ≤ ∑ j : Fin d, ((shiftVectors d L s).filter fun τ => ((x - τ) j).val % s ∈ S).card :=
        le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin d, (S.card * s ^ (d - 1)) :=
        Finset.sum_le_sum fun j _ => card_shifts_mod_in hs hdiv (by omega) x j S
    _ ≤ ∑ _j : Fin d, (2 * m * s ^ (d - 1)) :=
        Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_right _ hS_card
    _ = 2 * d * m * s ^ (d - 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

private lemma card_shifts_distToComp_eq {d L s m : ℕ} [NeZero L] [NeZero (L / s)]
    (hs : 1 ≤ s) (hdiv : s ∣ L) (h3s : 3 * s ≤ L) (hm1 : 1 ≤ m) (hm2 : 2 * m < s)
    (Ocubes : Finset (Torus d (L / s))) (x : Torus d L) :
    ((shiftVectors d L s).filter fun τ =>
      distToComp ((unionCubes L s Ocubes).image (· + τ)) x = m).card ≤
      2 * d * s ^ (d - 1) := by
  let S : Finset ℕ := {m - 1, s - m}
  have hS_card : S.card ≤ 2 := Finset.card_insert_le _ _
  have hsub : ((shiftVectors d L s).filter fun τ =>
      distToComp ((unionCubes L s Ocubes).image (· + τ)) x = m) ⊆
      Finset.univ.biUnion fun j : Fin d =>
        (shiftVectors d L s).filter fun τ => ((x - τ) j).val % s ∈ S := by
    intro τ hτ
    simp only [Finset.mem_filter, distToComp_translate] at hτ
    obtain ⟨_, j, hj⟩ := exists_coord_mod_of_distToComp_eq hs hdiv h3s hm1 hm2 Ocubes hτ.2
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, S,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨j, hτ.1, hj⟩
  calc ((shiftVectors d L s).filter fun τ =>
          distToComp ((unionCubes L s Ocubes).image (· + τ)) x = m).card
      ≤ ∑ j : Fin d, ((shiftVectors d L s).filter fun τ => ((x - τ) j).val % s ∈ S).card :=
        le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin d, (S.card * s ^ (d - 1)) :=
        Finset.sum_le_sum fun j _ => card_shifts_mod_in hs hdiv (by omega) x j S
    _ ≤ ∑ _j : Fin d, (2 * s ^ (d - 1)) :=
        Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_right _ hS_card
    _ = 2 * d * s ^ (d - 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-! ### 3b. Cutoff Identities and Gradient Bounds (Eq. (4.2)) -/

private lemma clamp01_mem_Icc (u : ℝ) : clamp01 u ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [clamp01, Set.mem_Icc, le_min_iff, le_max_iff, min_le_iff]
  exact ⟨⟨Or.inr le_rfl, zero_le_one⟩, Or.inr le_rfl⟩

private lemma clamp01_eq_zero_of_le {u : ℝ} (h : u ≤ 0) : clamp01 u = 0 := by
  simp [clamp01, max_eq_right h]

private lemma clamp01_eq_one_of_ge {u : ℝ} (h : 1 ≤ u) : clamp01 u = 1 := by
  have h0 : 0 ≤ u := le_trans zero_le_one h
  simp [clamp01, max_eq_left h0, min_eq_right h]

private lemma abs_clamp01_sub_le (u v : ℝ) : |clamp01 u - clamp01 v| ≤ |u - v| := by
  simp only [clamp01, abs_le]
  constructor
  · by_cases h1 : u ≤ v
    · simp only [abs_of_nonpos (sub_nonpos.mpr h1)]
      have hmax : max u 0 ≤ max v 0 := max_le_max_right 0 h1
      have hmin : min (max u 0) 1 ≤ min (max v 0) 1 := min_le_min_right 1 hmax
      by_cases hu0 : u ≤ 0
      · rw [max_eq_right hu0, min_eq_left zero_le_one]
        by_cases hv0 : v ≤ 0
        · rw [max_eq_right hv0, min_eq_left zero_le_one]; linarith
        · push_neg at hv0
          have : min (max v 0) 1 ≤ v := by rw [max_eq_left hv0.le]; exact min_le_left _ _
          linarith
      · push_neg at hu0
        have hv0 : 0 < v := lt_of_lt_of_le hu0 h1
        rw [max_eq_left hu0.le, max_eq_left hv0.le]
        by_cases hu1 : u ≤ 1
        · rw [min_eq_left hu1]; have := min_le_left v 1; linarith
        · push_neg at hu1
          rw [min_eq_right hu1.le, min_eq_right (le_trans hu1.le h1)]; linarith
    · push_neg at h1
      have hmax : max v 0 ≤ max u 0 := max_le_max_right 0 h1.le
      have hmin : min (max v 0) 1 ≤ min (max u 0) 1 := min_le_min_right 1 hmax
      have : 0 ≤ |u - v| := abs_nonneg _
      linarith
  · by_cases h1 : v ≤ u
    · simp only [abs_of_nonneg (sub_nonneg.mpr h1)]
      by_cases hv0 : v ≤ 0
      · rw [max_eq_right hv0, min_eq_left zero_le_one]
        by_cases hu0 : u ≤ 0
        · rw [max_eq_right hu0, min_eq_left zero_le_one]; linarith
        · push_neg at hu0
          have : min (max u 0) 1 ≤ u := by rw [max_eq_left hu0.le]; exact min_le_left _ _
          linarith
      · push_neg at hv0
        have hu0 : 0 < u := lt_of_lt_of_le hv0 h1
        rw [max_eq_left hu0.le, max_eq_left hv0.le]
        by_cases hv1 : v ≤ 1
        · rw [min_eq_left hv1]; have := min_le_left u 1; linarith
        · push_neg at hv1
          rw [min_eq_right hv1.le, min_eq_right (le_trans hv1.le h1)]; linarith
    · push_neg at h1
      have hmax : max u 0 ≤ max v 0 := max_le_max_right 0 h1.le
      have hmin : min (max u 0) 1 ≤ min (max v 0) 1 := min_le_min_right 1 hmax
      have : 0 ≤ |u - v| := abs_nonneg _
      linarith

private lemma gasCutoffs_props {d L : ℕ} [NeZero L]
    (O : Finset (Torus d L)) (w : ℕ) (hw : 1 ≤ w) (τ x : Torus d L) :
    gasPhi O w τ x ∈ Set.Icc (0 : ℝ) 1 ∧
    gasPhiPrime O w τ x ∈ Set.Icc (0 : ℝ) 1 ∧
    gasCutoff O w τ x ∈ Set.Icc (0 : ℝ) 1 ∧
    (gasPhi O w τ x) ^ 2 + (gasPhiPrime O w τ x) ^ 2 + (gasCutoff O w τ x) ^ 2 = 1 := by
  let Oτ := O.image (· + τ)
  by_cases hU : Oτ = Finset.univ
  · simp [gasPhi, gasPhiPrime, gasCutoff, Oτ, hU]
  · have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
    let v : ℕ := distToComp Oτ x
    have hθ1_mem : (Real.pi / 2) * clamp01 ((v : ℝ) / (w : ℝ) - 1) ∈ Set.Icc 0 (Real.pi / 2) := by
      have hc := clamp01_mem_Icc ((v : ℝ) / (w : ℝ) - 1)
      exact ⟨mul_nonneg (by positivity) hc.1, by nlinarith [Real.pi_pos, hc.1, hc.2]⟩
    have hθ2_mem : (Real.pi / 2) * clamp01 ((v : ℝ) / (w : ℝ)) ∈ Set.Icc 0 (Real.pi / 2) := by
      have hc := clamp01_mem_Icc ((v : ℝ) / (w : ℝ))
      exact ⟨mul_nonneg (by positivity) hc.1, by nlinarith [Real.pi_pos, hc.1, hc.2]⟩
    have hφ_mem : gasPhi O w τ x ∈ Set.Icc (0 : ℝ) 1 := by
      simp only [gasPhi, Oτ, hU, ↓reduceIte, Set.mem_Icc]
      exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi hθ1_mem.1 (by linarith [hθ1_mem.2, Real.pi_pos]),
        Real.sin_le_one _⟩
    have hφ'_mem : gasPhiPrime O w τ x ∈ Set.Icc (0 : ℝ) 1 := by
      simp only [gasPhiPrime, Oτ, hU, ↓reduceIte, Set.mem_Icc]
      exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ2_mem.1, Real.pi_pos], hθ2_mem.2⟩,
        Real.cos_le_one _⟩
    have hsq_le : (gasPhi O w τ x) ^ 2 + (gasPhiPrime O w τ x) ^ 2 ≤ 1 := by
      rcases le_or_gt v w with hle | hgt
      · have h0 : gasPhi O w τ x = 0 := by
          simp only [gasPhi, Oτ, hU, ↓reduceIte]
          have : (v : ℝ) / (w : ℝ) - 1 ≤ 0 := by
            rw [sub_nonpos, div_le_one hw_pos]; exact_mod_cast hle
          rw [clamp01_eq_zero_of_le this, mul_zero, Real.sin_zero]
        rw [h0]; nlinarith [hφ'_mem.1, hφ'_mem.2]
      · have h0 : gasPhiPrime O w τ x = 0 := by
          simp only [gasPhiPrime, Oτ, hU, ↓reduceIte]
          have : 1 ≤ (v : ℝ) / (w : ℝ) := by
            rw [one_le_div hw_pos]; exact_mod_cast hgt.le
          rw [clamp01_eq_one_of_ge this, mul_one, Real.cos_pi_div_two]
        rw [h0]; nlinarith [hφ_mem.1, hφ_mem.2]
    have hrem : 0 ≤ 1 - (gasPhi O w τ x) ^ 2 - (gasPhiPrime O w τ x) ^ 2 := by linarith
    have hψ_sq : (gasCutoff O w τ x) ^ 2 =
        1 - (gasPhi O w τ x) ^ 2 - (gasPhiPrime O w τ x) ^ 2 := by
      simp only [gasCutoff, max_eq_right hrem]
      exact Real.sq_sqrt hrem
    have hψ_mem : gasCutoff O w τ x ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨Real.sqrt_nonneg _, ?_⟩
      rw [gasCutoff, max_eq_right hrem]
      have h1 : 1 - (gasPhi O w τ x) ^ 2 - (gasPhiPrime O w τ x) ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg (gasPhi O w τ x), sq_nonneg (gasPhiPrime O w τ x)]
      exact (Real.sqrt_le_one).mpr h1
    exact ⟨hφ_mem, hφ'_mem, hψ_mem, by linarith⟩

private lemma gasPhi_eq_zero_of_le {d L : ℕ} [NeZero L]
    {O : Finset (Torus d L)} {w : ℕ} (hw : 1 ≤ w) {τ x : Torus d L}
    (hU : O.image (· + τ) ≠ Finset.univ) (hle : distToComp (O.image (· + τ)) x ≤ w) :
    gasPhi O w τ x = 0 := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  simp only [gasPhi, hU, ↓reduceIte]
  have : (distToComp (O.image (· + τ)) x : ℝ) / (w : ℝ) - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hw_pos]; exact_mod_cast hle
  rw [clamp01_eq_zero_of_le this, mul_zero, Real.sin_zero]

private lemma gasPhi_eq_one_of_ge {d L : ℕ} [NeZero L]
    {O : Finset (Torus d L)} {w : ℕ} (hw : 1 ≤ w) {τ x : Torus d L}
    (hge : 2 * w ≤ distToComp (O.image (· + τ)) x) :
    gasPhi O w τ x = 1 := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  simp only [gasPhi]
  split_ifs with hU
  · rfl
  · have : 1 ≤ (distToComp (O.image (· + τ)) x : ℝ) / (w : ℝ) - 1 := by
      have h2 : 2 * (w : ℝ) ≤ (distToComp (O.image (· + τ)) x : ℝ) := by exact_mod_cast hge
      rw [le_sub_iff_add_le, show (1 : ℝ) + 1 = 2 by norm_num, le_div_iff₀ hw_pos]
      linarith
    rw [clamp01_eq_one_of_ge this, mul_one, Real.sin_pi_div_two]

private lemma gasPhi_ne_zero_iff {d L : ℕ} [NeZero L]
    {O : Finset (Torus d L)} {w : ℕ} (hw : 1 ≤ w) {τ x : Torus d L}
    (hU : O.image (· + τ) ≠ Finset.univ) :
    gasPhi O w τ x ≠ 0 ↔ w < distToComp (O.image (· + τ)) x := by
  constructor
  · intro hne
    by_contra hle
    exact hne (gasPhi_eq_zero_of_le hw hU (not_lt.mp hle))
  · intro hgt
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
    simp only [gasPhi, hU, ↓reduceIte]
    have hc_pos : 0 < clamp01 ((distToComp (O.image (· + τ)) x : ℝ) / (w : ℝ) - 1) := by
      have h1 : 0 < (distToComp (O.image (· + τ)) x : ℝ) / (w : ℝ) - 1 := by
        rw [sub_pos, one_lt_div hw_pos]; exact_mod_cast hgt
      simp only [clamp01, lt_min_iff, lt_max_iff]
      exact ⟨Or.inl h1, zero_lt_one⟩
    have hc_le : clamp01 ((distToComp (O.image (· + τ)) x : ℝ) / (w : ℝ) - 1) ≤ 1 :=
      (clamp01_mem_Icc _).2
    have hsin : 0 < Real.sin ((Real.pi / 2) *
        clamp01 ((distToComp (O.image (· + τ)) x : ℝ) / (w : ℝ) - 1)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) hc_pos) (by nlinarith [Real.pi_pos])
    exact hsin.ne'

private lemma gasPhiPrime_eq_one_of_zero {d L : ℕ} [NeZero L]
    {O : Finset (Torus d L)} {w : ℕ} {τ x : Torus d L}
    (hU : O.image (· + τ) ≠ Finset.univ) (h0 : distToComp (O.image (· + τ)) x = 0) :
    gasPhiPrime O w τ x = 1 := by
  simp only [gasPhiPrime, hU, ↓reduceIte, h0, Nat.cast_zero, zero_div,
    clamp01_eq_zero_of_le le_rfl, mul_zero, Real.cos_zero]

private lemma gasPhiPrime_eq_zero_of_ge {d L : ℕ} [NeZero L]
    {O : Finset (Torus d L)} {w : ℕ} (hw : 1 ≤ w) {τ x : Torus d L}
    (hge : w ≤ distToComp (O.image (· + τ)) x) :
    gasPhiPrime O w τ x = 0 := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  simp only [gasPhiPrime]
  split_ifs with hU
  · rfl
  · have : 1 ≤ (distToComp (O.image (· + τ)) x : ℝ) / (w : ℝ) := by
      rw [one_le_div hw_pos]; exact_mod_cast hge
    rw [clamp01_eq_one_of_ge this, mul_one, Real.cos_pi_div_two]

private lemma gasPhiPrime_ne_zero_iff {d L : ℕ} [NeZero L]
    {O : Finset (Torus d L)} {w : ℕ} (hw : 1 ≤ w) {τ x : Torus d L}
    (hU : O.image (· + τ) ≠ Finset.univ) :
    gasPhiPrime O w τ x ≠ 0 ↔ distToComp (O.image (· + τ)) x < w := by
  constructor
  · intro hne
    by_contra hge
    exact hne (gasPhiPrime_eq_zero_of_ge hw (not_lt.mp hge))
  · intro hlt
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
    simp only [gasPhiPrime, hU, ↓reduceIte]
    have hc_lt : clamp01 ((distToComp (O.image (· + τ)) x : ℝ) / (w : ℝ)) < 1 := by
      have h1 : (distToComp (O.image (· + τ)) x : ℝ) / (w : ℝ) < 1 := by
        rw [div_lt_one hw_pos]; exact_mod_cast hlt
      have h0 : 0 ≤ (distToComp (O.image (· + τ)) x : ℝ) / (w : ℝ) := by positivity
      simp only [clamp01, max_eq_left h0, min_eq_left h1.le]
      exact h1
    have hc_ge : 0 ≤ clamp01 ((distToComp (O.image (· + τ)) x : ℝ) / (w : ℝ)) :=
      (clamp01_mem_Icc _).1
    have hcos : 0 < Real.cos ((Real.pi / 2) *
        clamp01 ((distToComp (O.image (· + τ)) x : ℝ) / (w : ℝ))) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    exact hcos.ne'

private lemma gasCutoff_eq_zero_of_zero {d L : ℕ} [NeZero L]
    {O : Finset (Torus d L)} {w : ℕ} (hw : 1 ≤ w) {τ x : Torus d L}
    (hU : O.image (· + τ) ≠ Finset.univ) (h0 : distToComp (O.image (· + τ)) x = 0) :
    gasCutoff O w τ x = 0 := by
  have hp := gasCutoffs_props O w hw τ x
  have h1 := gasPhiPrime_eq_one_of_zero (w := w) hU h0
  have hle0 : distToComp (O.image (· + τ)) x ≤ w := by omega
  have h2 := gasPhi_eq_zero_of_le hw hU hle0
  have hsq : (gasCutoff O w τ x) ^ 2 = 0 := by nlinarith [hp.2.2.2]
  exact sq_eq_zero_iff.mp hsq

private lemma gasCutoff_eq_zero_of_ge {d L : ℕ} [NeZero L]
    {O : Finset (Torus d L)} {w : ℕ} (hw : 1 ≤ w) {τ x : Torus d L}
    (hge : 2 * w ≤ distToComp (O.image (· + τ)) x) :
    gasCutoff O w τ x = 0 := by
  have hp := gasCutoffs_props O w hw τ x
  have h1 := gasPhi_eq_one_of_ge hw hge
  have hge' : w ≤ distToComp (O.image (· + τ)) x := by omega
  have h2 := gasPhiPrime_eq_zero_of_ge hw hge'
  have hsq : (gasCutoff O w τ x) ^ 2 = 0 := by nlinarith [hp.2.2.2]
  exact sq_eq_zero_iff.mp hsq

private lemma gasCutoff_eq_sin_of_le {d L : ℕ} [NeZero L]
    {O : Finset (Torus d L)} {w : ℕ} (hw : 1 ≤ w) {τ x : Torus d L}
    (hU : O.image (· + τ) ≠ Finset.univ) (hle : distToComp (O.image (· + τ)) x ≤ w) :
    gasCutoff O w τ x = Real.sin ((Real.pi / 2) *
      clamp01 ((distToComp (O.image (· + τ)) x : ℝ) / (w : ℝ))) := by
  have h0 := gasPhi_eq_zero_of_le hw hU hle
  set θ := (Real.pi / 2) * clamp01 ((distToComp (O.image (· + τ)) x : ℝ) / (w : ℝ))
  have hθ_mem : θ ∈ Set.Icc 0 (Real.pi / 2) := by
    have hc := clamp01_mem_Icc ((distToComp (O.image (· + τ)) x : ℝ) / (w : ℝ))
    simp only [θ, Set.mem_Icc]
    exact ⟨mul_nonneg (by positivity) hc.1, by nlinarith [Real.pi_pos, hc.1, hc.2]⟩
  have hsin_nonneg : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ_mem.1 (by linarith [hθ_mem.2, Real.pi_pos])
  have hφ' : gasPhiPrime O w τ x = Real.cos θ := by simp only [gasPhiPrime, hU, ↓reduceIte, θ]
  have hrem : 1 - (gasPhi O w τ x) ^ 2 - (gasPhiPrime O w τ x) ^ 2 = (Real.sin θ) ^ 2 := by
    rw [h0, hφ']; linarith [Real.sin_sq_add_cos_sq θ]
  simp only [gasCutoff, hrem, max_eq_right (sq_nonneg _), Real.sqrt_sq hsin_nonneg]

private lemma gasCutoff_eq_cos_of_ge {d L : ℕ} [NeZero L]
    {O : Finset (Torus d L)} {w : ℕ} (hw : 1 ≤ w) {τ x : Torus d L}
    (hU : O.image (· + τ) ≠ Finset.univ) (hge : w ≤ distToComp (O.image (· + τ)) x) :
    gasCutoff O w τ x = Real.cos ((Real.pi / 2) *
      clamp01 ((distToComp (O.image (· + τ)) x : ℝ) / (w : ℝ) - 1)) := by
  have h0 := gasPhiPrime_eq_zero_of_ge hw hge
  set θ := (Real.pi / 2) * clamp01 ((distToComp (O.image (· + τ)) x : ℝ) / (w : ℝ) - 1)
  have hθ_mem : θ ∈ Set.Icc 0 (Real.pi / 2) := by
    have hc := clamp01_mem_Icc ((distToComp (O.image (· + τ)) x : ℝ) / (w : ℝ) - 1)
    simp only [θ, Set.mem_Icc]
    exact ⟨mul_nonneg (by positivity) hc.1, by nlinarith [Real.pi_pos, hc.1, hc.2]⟩
  have hcos_nonneg : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ_mem.1, Real.pi_pos], hθ_mem.2⟩
  have hφ : gasPhi O w τ x = Real.sin θ := by simp only [gasPhi, hU, ↓reduceIte, θ]
  have hrem : 1 - (gasPhi O w τ x) ^ 2 - (gasPhiPrime O w τ x) ^ 2 = (Real.cos θ) ^ 2 := by
    rw [h0, hφ]; linarith [Real.sin_sq_add_cos_sq θ]
  simp only [gasCutoff, hrem, max_eq_right (sq_nonneg _), Real.sqrt_sq hcos_nonneg]

private lemma gasCutoffs_gradSq_le {d L s w : ℕ} [NeZero L] [NeZero (L / s)]
    (hs : 1 ≤ s) (hdiv : s ∣ L) (h3s : 3 * s ≤ L) (hw : 1 ≤ w) (h8w : 8 * w ≤ s)
    (Ocubes : Finset (Torus d (L / s))) (τ : Torus d L) :
    let O := unionCubes L s Ocubes
    let nO : ℝ := ((boundaryCubes Ocubes).card : ℝ)
    torusGradSq (gasPhi O w τ) ≤ 32 * (d : ℝ) ^ 2 / (w : ℝ) * ((s ^ (d - 1) : ℕ) : ℝ) * nO ∧
    torusGradSq (gasPhiPrime O w τ) ≤ 32 * (d : ℝ) ^ 2 / (w : ℝ) * ((s ^ (d - 1) : ℕ) : ℝ) * nO ∧
    torusGradSq (gasCutoff O w τ) ≤ 32 * (d : ℝ) ^ 2 / (w : ℝ) * ((s ^ (d - 1) : ℕ) : ℝ) * nO := by
  intro O nO
  let Oτ := O.image (· + τ)
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  by_cases hU : Oτ = Finset.univ
  · have hconst : ∀ g : Torus d L → ℝ, (∀ x y, g x = g y) → torusGradSq g = 0 := by
      intro g hg
      simp only [torusGradSq]
      have : ∀ x y : Torus d L, (if torusAdj x y then (g x - g y) ^ 2 else 0) = 0 := by
        intro x y; rw [hg x y]; simp
      simp [this]
    have hnn : 0 ≤ 32 * (d : ℝ) ^ 2 / (w : ℝ) * ((s ^ (d - 1) : ℕ) : ℝ) * nO := by positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [hconst _ fun x y => by simp [gasPhi, Oτ, hU]]; exact hnn
    · rw [hconst _ fun x y => by simp [gasPhiPrime, Oτ, hU]]; exact hnn
    · rw [hconst _ fun x y => by simp [gasCutoff, gasPhi, gasPhiPrime, Oτ, hU]]; exact hnn
  · -- Non-trivial case Oτ ≠ univ
    let S : Finset (Torus d L) :=
      Finset.univ.filter fun x => 0 < distToComp Oτ x ∧ distToComp Oτ x ≤ 2 * w
    have hS_card : (S.card : ℝ) ≤ 4 * (d : ℝ) * (w : ℝ) * ((s ^ (d - 1) : ℕ) : ℝ) * nO := by
      have h := card_distToComp_le hs hdiv h3s (by omega : 2 * w ≤ s) Ocubes τ
      have hcast : (S.card : ℝ) ≤ ((2 * d * (2 * w) * s ^ (d - 1) * (boundaryCubes Ocubes).card : ℕ) : ℝ) := by
        exact_mod_cast h
      simp only [Nat.cast_mul, Nat.cast_ofNat] at hcast
      dsimp only [nO]; linarith
    -- Helper: if g changes by ≤ 2/w across adjacent bonds and g x = g y whenever x ∉ S ∧ y ∉ S
    have hGradOf : ∀ g : Torus d L → ℝ,
        (∀ x y, torusAdj x y → |g x - g y| ≤ 2 / (w : ℝ)) →
        (∀ x y, torusAdj x y → x ∉ S → y ∉ S → g x = g y) →
        torusGradSq g ≤ 32 * (d : ℝ) ^ 2 / (w : ℝ) * ((s ^ (d - 1) : ℕ) : ℝ) * nO := by
      intro g hLip hZero
      have hterm : ∀ x y : Torus d L,
          (if torusAdj x y then (g x - g y) ^ 2 else 0) ≤
            (if torusAdj x y ∧ x ∈ S then (2 / (w : ℝ)) ^ 2 else 0) +
            (if torusAdj x y ∧ y ∈ S then (2 / (w : ℝ)) ^ 2 else 0) := by
        intro x y
        by_cases hadj : torusAdj x y
        · have hsq : (g x - g y) ^ 2 ≤ (2 / (w : ℝ)) ^ 2 := by
            rw [← sq_abs (g x - g y)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hLip x y hadj) 2
          by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
          · simp only [hadj, hx, hy, and_self, ↓reduceIte]; linarith [sq_nonneg (2 / (w : ℝ))]
          · simp only [hadj, hx, hy, and_self, and_false, ↓reduceIte, add_zero]; exact hsq
          · simp only [hadj, hx, hy, and_self, and_false, ↓reduceIte, zero_add]; exact hsq
          · simp only [hadj, hx, hy, and_false, ↓reduceIte, add_zero, hZero x y hadj hx hy,
              sub_self, zero_pow (by norm_num : 2 ≠ 0), le_rfl]
        · simp [hadj]
      have hsum1 : ∑ x : Torus d L, ∑ y : Torus d L,
            (if torusAdj x y ∧ x ∈ S then (2 / (w : ℝ)) ^ 2 else 0) ≤
          (2 * (d : ℝ)) * (S.card : ℝ) * (2 / (w : ℝ)) ^ 2 := by
        calc ∑ x : Torus d L, ∑ y : Torus d L,
                (if torusAdj x y ∧ x ∈ S then (2 / (w : ℝ)) ^ 2 else 0)
            = ∑ x ∈ S, ∑ y : Torus d L, (if torusAdj x y then (2 / (w : ℝ)) ^ 2 else 0) := by
              rw [← Finset.sum_subset (Finset.subset_univ S)]
              · refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y _ => by simp [hx]
              · intro x _ hx; simp [hx]
          _ = ∑ x ∈ S, ((Finset.univ.filter fun y => torusAdj x y).card : ℝ) * (2 / (w : ℝ)) ^ 2 := by
              refine Finset.sum_congr rfl fun x _ => by simp [Finset.sum_ite]
          _ ≤ ∑ _x ∈ S, (2 * (d : ℝ)) * (2 / (w : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun x _ =>
                mul_le_mul_of_nonneg_right (by exact_mod_cast card_torusAdj_le x) (sq_nonneg _)
          _ = (2 * (d : ℝ)) * (S.card : ℝ) * (2 / (w : ℝ)) ^ 2 := by
              simp only [Finset.sum_const, nsmul_eq_mul]; ring
      have hsum2 : ∑ x : Torus d L, ∑ y : Torus d L,
            (if torusAdj x y ∧ y ∈ S then (2 / (w : ℝ)) ^ 2 else 0) =
          ∑ x : Torus d L, ∑ y : Torus d L,
            (if torusAdj x y ∧ x ∈ S then (2 / (w : ℝ)) ^ 2 else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          by_cases h : torusAdj y x
          · simp [h, torusAdj_symm h]
          · have h' : ¬ torusAdj x y := fun hxy => h (torusAdj_symm hxy)
            simp [h, h']
      have htot : torusGradSq g ≤ (2 * (d : ℝ)) * (S.card : ℝ) * (2 / (w : ℝ)) ^ 2 := by
        unfold torusGradSq
        have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
          Finset.sum_le_sum (s := Finset.univ) fun y _ => hterm x y
        simp only [Finset.sum_add_distrib] at hsum_le
        linarith
      have hsimp : (2 * (d : ℝ)) * (4 * (d : ℝ) * (w : ℝ) * ((s ^ (d - 1) : ℕ) : ℝ) * nO) *
          (2 / (w : ℝ)) ^ 2 = 32 * (d : ℝ) ^ 2 / (w : ℝ) * ((s ^ (d - 1) : ℕ) : ℝ) * nO := by
        field_simp [hw_pos.ne']; ring
      have hmul : (2 * (d : ℝ)) * (S.card : ℝ) * (2 / (w : ℝ)) ^ 2 ≤
          (2 * (d : ℝ)) * (4 * (d : ℝ) * (w : ℝ) * ((s ^ (d - 1) : ℕ) : ℝ) * nO) *
          (2 / (w : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hS_card (by positivity)) (sq_nonneg _)
      linarith
    have hdiff_v : ∀ x y, torusAdj x y →
        |(distToComp Oτ x : ℝ) - (distToComp Oτ y : ℝ)| ≤ 1 := by
      intro x y hadj
      have h1 : (distToComp Oτ x : ℝ) ≤ (distToComp Oτ y : ℝ) + 1 := by
        exact_mod_cast distToComp_adj_le Oτ hadj
      have h2 : (distToComp Oτ y : ℝ) ≤ (distToComp Oτ x : ℝ) + 1 := by
        exact_mod_cast distToComp_adj_le Oτ (torusAdj_symm hadj)
      rw [abs_le]; constructor <;> linarith
    have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
    have hLipSin : ∀ a b : ℝ, |Real.sin a - Real.sin b| ≤ |a - b| := fun a b => by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul a b
    have hLipCos : ∀ a b : ℝ, |Real.cos a - Real.cos b| ≤ |a - b| := fun a b => by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul a b
    refine ⟨hGradOf _ ?_ ?_, hGradOf _ ?_ ?_, hGradOf _ ?_ ?_⟩
    · -- Lip gasPhi
      intro x y hadj
      simp only [gasPhi, Oτ, hU, ↓reduceIte]
      calc |Real.sin ((Real.pi / 2) * clamp01 ((distToComp Oτ x : ℝ) / (w : ℝ) - 1)) -
              Real.sin ((Real.pi / 2) * clamp01 ((distToComp Oτ y : ℝ) / (w : ℝ) - 1))|
          ≤ |(Real.pi / 2) * clamp01 ((distToComp Oτ x : ℝ) / (w : ℝ) - 1) -
              (Real.pi / 2) * clamp01 ((distToComp Oτ y : ℝ) / (w : ℝ) - 1)| := hLipSin _ _
        _ = (Real.pi / 2) * |clamp01 ((distToComp Oτ x : ℝ) / (w : ℝ) - 1) -
              clamp01 ((distToComp Oτ y : ℝ) / (w : ℝ) - 1)| := by
            rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
        _ ≤ (Real.pi / 2) * |((distToComp Oτ x : ℝ) / (w : ℝ) - 1) -
              ((distToComp Oτ y : ℝ) / (w : ℝ) - 1)| :=
            mul_le_mul_of_nonneg_left (abs_clamp01_sub_le _ _) (by positivity)
        _ = (Real.pi / 2) * (|(distToComp Oτ x : ℝ) - (distToComp Oτ y : ℝ)| / (w : ℝ)) := by
            congr 1; rw [sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos hw_pos]
        _ ≤ 2 * (1 / (w : ℝ)) := mul_le_mul hpi (div_le_div_of_nonneg_right (hdiff_v x y hadj) hw_pos.le)
            (by positivity) (by positivity)
        _ = 2 / (w : ℝ) := by ring
    · -- Zero gasPhi outside S
      intro x y hadj hx hy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt, not_le] at hx hy
      have h1 := distToComp_adj_le Oτ hadj
      have h2 := distToComp_adj_le Oτ (torusAdj_symm hadj)
      rcases hx with hx0 | hxhi <;> rcases hy with hy0 | hyhi
      · have hx' : distToComp Oτ x ≤ w := by omega
        have hy' : distToComp Oτ y ≤ w := by omega
        rw [gasPhi_eq_zero_of_le hw hU hx', gasPhi_eq_zero_of_le hw hU hy']
      · omega
      · omega
      · have hx' : 2 * w ≤ distToComp Oτ x := by omega
        have hy' : 2 * w ≤ distToComp Oτ y := by omega
        rw [gasPhi_eq_one_of_ge hw hx', gasPhi_eq_one_of_ge hw hy']
    · -- Lip gasPhiPrime
      intro x y hadj
      simp only [gasPhiPrime, Oτ, hU, ↓reduceIte]
      calc |Real.cos ((Real.pi / 2) * clamp01 ((distToComp Oτ x : ℝ) / (w : ℝ))) -
              Real.cos ((Real.pi / 2) * clamp01 ((distToComp Oτ y : ℝ) / (w : ℝ)))|
          ≤ |(Real.pi / 2) * clamp01 ((distToComp Oτ x : ℝ) / (w : ℝ)) -
              (Real.pi / 2) * clamp01 ((distToComp Oτ y : ℝ) / (w : ℝ))| := hLipCos _ _
        _ = (Real.pi / 2) * |clamp01 ((distToComp Oτ x : ℝ) / (w : ℝ)) -
              clamp01 ((distToComp Oτ y : ℝ) / (w : ℝ))| := by
            rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
        _ ≤ (Real.pi / 2) * |(distToComp Oτ x : ℝ) / (w : ℝ) - (distToComp Oτ y : ℝ) / (w : ℝ)| :=
            mul_le_mul_of_nonneg_left (abs_clamp01_sub_le _ _) (by positivity)
        _ = (Real.pi / 2) * (|(distToComp Oτ x : ℝ) - (distToComp Oτ y : ℝ)| / (w : ℝ)) := by
            congr 1; rw [← sub_div, abs_div, abs_of_pos hw_pos]
        _ ≤ 2 * (1 / (w : ℝ)) := mul_le_mul hpi (div_le_div_of_nonneg_right (hdiff_v x y hadj) hw_pos.le)
            (by positivity) (by positivity)
        _ = 2 / (w : ℝ) := by ring
    · -- Zero gasPhiPrime outside S
      intro x y hadj hx hy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt, not_le] at hx hy
      have h1 := distToComp_adj_le Oτ hadj
      have h2 := distToComp_adj_le Oτ (torusAdj_symm hadj)
      rcases hx with hx0 | hxhi <;> rcases hy with hy0 | hyhi
      · have hx' : distToComp Oτ x = 0 := by omega
        have hy' : distToComp Oτ y = 0 := by omega
        rw [gasPhiPrime_eq_one_of_zero (w := w) hU hx', gasPhiPrime_eq_one_of_zero (w := w) hU hy']
      · omega
      · omega
      · have hx' : w ≤ distToComp Oτ x := by omega
        have hy' : w ≤ distToComp Oτ y := by omega
        rw [gasPhiPrime_eq_zero_of_ge hw hx', gasPhiPrime_eq_zero_of_ge hw hy']
    · -- Lip gasCutoff
      intro x y hadj
      have h1 := distToComp_adj_le Oτ hadj
      have h2 := distToComp_adj_le Oτ (torusAdj_symm hadj)
      by_cases hx : distToComp Oτ x ≤ w
      · by_cases hy : distToComp Oτ y ≤ w
        · rw [gasCutoff_eq_sin_of_le hw hU hx, gasCutoff_eq_sin_of_le hw hU hy]
          calc |Real.sin ((Real.pi / 2) * clamp01 ((distToComp Oτ x : ℝ) / (w : ℝ))) -
                  Real.sin ((Real.pi / 2) * clamp01 ((distToComp Oτ y : ℝ) / (w : ℝ)))|
              ≤ |(Real.pi / 2) * clamp01 ((distToComp Oτ x : ℝ) / (w : ℝ)) -
                  (Real.pi / 2) * clamp01 ((distToComp Oτ y : ℝ) / (w : ℝ))| := hLipSin _ _
            _ = (Real.pi / 2) * |clamp01 ((distToComp Oτ x : ℝ) / (w : ℝ)) -
                  clamp01 ((distToComp Oτ y : ℝ) / (w : ℝ))| := by
                rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
            _ ≤ (Real.pi / 2) * |(distToComp Oτ x : ℝ) / (w : ℝ) - (distToComp Oτ y : ℝ) / (w : ℝ)| :=
                mul_le_mul_of_nonneg_left (abs_clamp01_sub_le _ _) (by positivity)
            _ = (Real.pi / 2) * (|(distToComp Oτ x : ℝ) - (distToComp Oτ y : ℝ)| / (w : ℝ)) := by
                congr 1; rw [← sub_div, abs_div, abs_of_pos hw_pos]
            _ ≤ 2 * (1 / (w : ℝ)) := mul_le_mul hpi
                (div_le_div_of_nonneg_right (hdiff_v x y hadj) hw_pos.le) (by positivity) (by positivity)
            _ = 2 / (w : ℝ) := by ring
        · -- hx : v x ≤ w, hy : w < v y, and v y ≤ v x + 1, so v x = w
          have hxw : w ≤ distToComp Oτ x := by omega
          have hyw : w ≤ distToComp Oτ y := by omega
          rw [gasCutoff_eq_cos_of_ge hw hU hxw, gasCutoff_eq_cos_of_ge hw hU hyw]
          calc |Real.cos ((Real.pi / 2) * clamp01 ((distToComp Oτ x : ℝ) / (w : ℝ) - 1)) -
                  Real.cos ((Real.pi / 2) * clamp01 ((distToComp Oτ y : ℝ) / (w : ℝ) - 1))|
              ≤ |(Real.pi / 2) * clamp01 ((distToComp Oτ x : ℝ) / (w : ℝ) - 1) -
                  (Real.pi / 2) * clamp01 ((distToComp Oτ y : ℝ) / (w : ℝ) - 1)| := hLipCos _ _
            _ = (Real.pi / 2) * |clamp01 ((distToComp Oτ x : ℝ) / (w : ℝ) - 1) -
                  clamp01 ((distToComp Oτ y : ℝ) / (w : ℝ) - 1)| := by
                rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
            _ ≤ (Real.pi / 2) * |((distToComp Oτ x : ℝ) / (w : ℝ) - 1) -
                  ((distToComp Oτ y : ℝ) / (w : ℝ) - 1)| :=
                mul_le_mul_of_nonneg_left (abs_clamp01_sub_le _ _) (by positivity)
            _ = (Real.pi / 2) * (|(distToComp Oτ x : ℝ) - (distToComp Oτ y : ℝ)| / (w : ℝ)) := by
                congr 1; rw [sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos hw_pos]
            _ ≤ 2 * (1 / (w : ℝ)) := mul_le_mul hpi
                (div_le_div_of_nonneg_right (hdiff_v x y hadj) hw_pos.le) (by positivity) (by positivity)
            _ = 2 / (w : ℝ) := by ring
      · have hxw : w ≤ distToComp Oτ x := by omega
        have hyw : w ≤ distToComp Oτ y := by omega
        rw [gasCutoff_eq_cos_of_ge hw hU hxw, gasCutoff_eq_cos_of_ge hw hU hyw]
        calc |Real.cos ((Real.pi / 2) * clamp01 ((distToComp Oτ x : ℝ) / (w : ℝ) - 1)) -
                Real.cos ((Real.pi / 2) * clamp01 ((distToComp Oτ y : ℝ) / (w : ℝ) - 1))|
            ≤ |(Real.pi / 2) * clamp01 ((distToComp Oτ x : ℝ) / (w : ℝ) - 1) -
                (Real.pi / 2) * clamp01 ((distToComp Oτ y : ℝ) / (w : ℝ) - 1)| := hLipCos _ _
          _ = (Real.pi / 2) * |clamp01 ((distToComp Oτ x : ℝ) / (w : ℝ) - 1) -
                clamp01 ((distToComp Oτ y : ℝ) / (w : ℝ) - 1)| := by
              rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
          _ ≤ (Real.pi / 2) * |((distToComp Oτ x : ℝ) / (w : ℝ) - 1) -
                ((distToComp Oτ y : ℝ) / (w : ℝ) - 1)| :=
              mul_le_mul_of_nonneg_left (abs_clamp01_sub_le _ _) (by positivity)
          _ = (Real.pi / 2) * (|(distToComp Oτ x : ℝ) - (distToComp Oτ y : ℝ)| / (w : ℝ)) := by
              congr 1; rw [sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos hw_pos]
          _ ≤ 2 * (1 / (w : ℝ)) := mul_le_mul hpi
              (div_le_div_of_nonneg_right (hdiff_v x y hadj) hw_pos.le) (by positivity) (by positivity)
          _ = 2 / (w : ℝ) := by ring
    · -- Zero gasCutoff outside S
      intro x y _ hx hy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt, not_le] at hx hy
      have hx0 : gasCutoff O w τ x = 0 := by
        rcases hx with h0 | hhi
        · have hx' : distToComp Oτ x = 0 := by omega
          exact gasCutoff_eq_zero_of_zero hw hU hx'
        · have hx' : 2 * w ≤ distToComp Oτ x := by omega
          exact gasCutoff_eq_zero_of_ge hw hx'
      have hy0 : gasCutoff O w τ y = 0 := by
        rcases hy with h0 | hhi
        · have hy' : distToComp Oτ y = 0 := by omega
          exact gasCutoff_eq_zero_of_zero hw hU hy'
        · have hy' : 2 * w ≤ distToComp Oτ y := by omega
          exact gasCutoff_eq_zero_of_ge hw hy'
      rw [hx0, hy0]

/-! ### 4. Heavy-Rich Gluing Construction and Proof of Proposition 4.2 -/

private noncomputable def gluedStateH {d L : ℕ} [NeZero L] {U : Repulsion}
    (A : Finset (Torus d L)) (hA : A ≠ Finset.univ)
    (f Φ : State d L U) (t : Torus d L) : State d L U :=
  let Ac : Finset (Torus d L) := Finset.univ \ A
  let Aint : Finset (Torus d L) := Finset.univ.filter fun x => 2 ≤ distToComp A x
  let Φt := translateState Φ t
  let PA := marginalLaw f.heavyLaw A
  let PAc := marginalLaw Φt.heavyLaw Ac
  have hdisj : Disjoint A Ac := Finset.disjoint_sdiff
  have hAint_sub : Aint ⊆ A := by
    intro x hx
    simp only [Aint, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    by_contra hnot
    have := (distToComp_eq_zero_iff hA x).mpr hnot
    omega
  { heavyLaw := fun W => PA (W ∩ A) * PAc (W ∩ Ac)
    heavyLaw_nonneg := fun W =>
      mul_nonneg (marginalLaw_nonneg f.heavyLaw f.heavyLaw_nonneg A _)
        (marginalLaw_nonneg Φt.heavyLaw Φt.heavyLaw_nonneg Ac _)
    heavyLaw_sum := by
      have h := (shannonEnt_product_disjoint hdisj PA PAc
        (marginalLaw_eq_zero_of_not_subset f.heavyLaw A)
        (marginalLaw_eq_zero_of_not_subset Φt.heavyLaw Ac)
        (marginalLaw_sum f.heavyLaw f.heavyLaw_sum A)
        (marginalLaw_sum Φt.heavyLaw Φt.heavyLaw_sum Ac)).1
      have huniv : A ∪ Ac = Finset.univ := by ext x; simp [Ac]
      simpa [huniv] using h
    dm := fun W =>
      let ΓA :=
        if PA (W ∩ A) = 0 then 0
        else ∑ W₁ : Finset (Torus d L),
          if W₁ ∩ A = W ∩ A then
            ((f.heavyLaw W₁ / PA (W ∩ A) : ℝ) : ℂ) •
              (projMatrix Aint * f.dm W₁ * projMatrix Aint)
          else 0
      let ΓAc :=
        if PAc (W ∩ Ac) = 0 then 0
        else ∑ W₂ : Finset (Torus d L),
          if W₂ ∩ Ac = W ∩ Ac then
            ((Φt.heavyLaw W₂ / PAc (W ∩ Ac) : ℝ) : ℂ) •
              (projMatrix Ac * Φt.dm W₂ * projMatrix Ac)
          else 0
      ΓA + ΓAc
    dm_admissible := fun W => by
      dsimp only
      let α : Finset (Torus d L) → ℝ := fun W₁ =>
        if PA (W ∩ A) = 0 then 0 else if W₁ ∩ A = W ∩ A then f.heavyLaw W₁ / PA (W ∩ A) else 0
      let β : Finset (Torus d L) → ℝ := fun W₂ =>
        if PAc (W ∩ Ac) = 0 then 0 else if W₂ ∩ Ac = W ∩ Ac then Φt.heavyLaw W₂ / PAc (W ∩ Ac) else 0
      have hα0 : ∀ W₁, 0 ≤ α W₁ := fun W₁ => by
        simp only [α]; split_ifs
        · exact le_rfl
        · exact div_nonneg (f.heavyLaw_nonneg W₁) (marginalLaw_nonneg f.heavyLaw f.heavyLaw_nonneg A _)
        · exact le_rfl
      have hβ0 : ∀ W₂, 0 ≤ β W₂ := fun W₂ => by
        simp only [β]; split_ifs
        · exact le_rfl
        · exact div_nonneg (Φt.heavyLaw_nonneg W₂) (marginalLaw_nonneg Φt.heavyLaw Φt.heavyLaw_nonneg Ac _)
        · exact le_rfl
      have hα_sum : ∑ W₁, α W₁ ≤ 1 := by
        by_cases h0 : PA (W ∩ A) = 0
        · simp [α, h0]
        · have : ∑ W₁, α W₁ = (∑ W₁, if W₁ ∩ A = W ∩ A then f.heavyLaw W₁ else 0) / PA (W ∩ A) := by
            simp only [α, h0, ↓reduceIte, Finset.sum_div]
            refine Finset.sum_congr rfl fun W₁ _ => by split_ifs <;> simp
          rw [this]; exact le_of_eq (div_self h0)
      have hβ_sum : ∑ W₂, β W₂ ≤ 1 := by
        by_cases h0 : PAc (W ∩ Ac) = 0
        · simp [β, h0]
        · have : ∑ W₂, β W₂ = (∑ W₂, if W₂ ∩ Ac = W ∩ Ac then Φt.heavyLaw W₂ else 0) / PAc (W ∩ Ac) := by
            simp only [β, h0, ↓reduceIte, Finset.sum_div]
            refine Finset.sum_congr rfl fun W₂ _ => by split_ifs <;> simp
          rw [this]; exact le_of_eq (div_self h0)
      let φSum : Finset (Torus d L) ⊕ Finset (Torus d L) → Torus d L → ℝ :=
        Sum.elim (fun W₁ x => if x ∈ Aint then Real.sqrt (α W₁) else 0)
          (fun W₂ x => if x ∈ Ac then Real.sqrt (β W₂) else 0)
      let ΓSum : Finset (Torus d L) ⊕ Finset (Torus d L) → Matrix (Torus d L) (Torus d L) ℂ :=
        Sum.elim f.dm Φt.dm
      have hsum_le : ∀ x : Torus d L, ∑ i, (φSum i x) ^ 2 ≤ 1 := by
        intro x
        rw [Fintype.sum_sum_type]
        by_cases hxA : x ∈ Aint
        · have hxAc : x ∉ Ac := fun h => (Finset.mem_sdiff.mp h).2 (hAint_sub hxA)
          simp only [φSum, Sum.elim_inl, Sum.elim_inr, hxA, hxAc, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0),
            Finset.sum_const_zero, add_zero]
          calc ∑ W₁, (Real.sqrt (α W₁)) ^ 2 = ∑ W₁, α W₁ :=
                Finset.sum_congr rfl fun W₁ _ => Real.sq_sqrt (hα0 W₁)
            _ ≤ 1 := hα_sum
        · by_cases hxAc : x ∈ Ac
          · simp only [φSum, Sum.elim_inl, Sum.elim_inr, hxA, hxAc, ↓reduceIte,
              zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, zero_add]
            calc ∑ W₂, (Real.sqrt (β W₂)) ^ 2 = ∑ W₂, β W₂ :=
                  Finset.sum_congr rfl fun W₂ _ => Real.sq_sqrt (hβ0 W₂)
              _ ≤ 1 := hβ_sum
          · simp [φSum, hxA, hxAc]
      have hDM := isOneParticleDM_diag_sum Finset.univ φSum ΓSum hsum_le (fun i _ => by
        cases i with
        | inl W₁ => exact (f.dm_admissible W₁).1
        | inr W₂ => exact (Φt.dm_admissible W₂).1)
      have hEqM : (∑ i, diagReal (φSum i) * ΓSum i * diagReal (φSum i)) =
          (if PA (W ∩ A) = 0 then 0 else ∑ W₁, if W₁ ∩ A = W ∩ A then
            ((f.heavyLaw W₁ / PA (W ∩ A) : ℝ) : ℂ) • (projMatrix Aint * f.dm W₁ * projMatrix Aint) else 0) +
          (if PAc (W ∩ Ac) = 0 then 0 else ∑ W₂, if W₂ ∩ Ac = W ∩ Ac then
            ((Φt.heavyLaw W₂ / PAc (W ∩ Ac) : ℝ) : ℂ) • (projMatrix Ac * Φt.dm W₂ * projMatrix Ac) else 0) := by
        rw [Fintype.sum_sum_type]
        congr 1
        · by_cases h0 : PA (W ∩ A) = 0
          · simp only [h0, ↓reduceIte]
            refine Finset.sum_eq_zero fun W₁ _ => ?_
            ext x y; simp [φSum, α, h0, diagReal_mul_matrix_mul_diagReal_apply]
          · simp only [h0, ↓reduceIte]
            refine Finset.sum_congr rfl fun W₁ _ => ?_
            ext x y
            rw [diagReal_mul_matrix_mul_diagReal_apply]
            by_cases heq : W₁ ∩ A = W ∩ A
            · simp only [φSum, Sum.elim_inl, α, h0, heq, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
                projMatrix_mul_matrix_mul_projMatrix_apply]
              by_cases hx : x ∈ Aint
              · by_cases hy : y ∈ Aint
                · simp only [hx, hy, and_self, ↓reduceIte]
                  have hsq : (Real.sqrt (f.heavyLaw W₁ / PA (W ∩ A)) : ℂ) *
                      (Real.sqrt (f.heavyLaw W₁ / PA (W ∩ A)) : ℂ) =
                      ((f.heavyLaw W₁ / PA (W ∩ A) : ℝ) : ℂ) := by
                    exact_mod_cast Real.mul_self_sqrt (div_nonneg (f.heavyLaw_nonneg W₁)
                      (marginalLaw_nonneg f.heavyLaw f.heavyLaw_nonneg A _))
                  dsimp only [PA, ΓSum] at hsq ⊢
                  rw [mul_right_comm, hsq]; rfl
                · simp [hx, hy]
              · simp [hx]
            · simp [φSum, α, h0, heq]
        · by_cases h0 : PAc (W ∩ Ac) = 0
          · simp only [h0, ↓reduceIte]
            refine Finset.sum_eq_zero fun W₂ _ => ?_
            ext x y; simp [φSum, β, h0, diagReal_mul_matrix_mul_diagReal_apply]
          · simp only [h0, ↓reduceIte]
            refine Finset.sum_congr rfl fun W₂ _ => ?_
            ext x y
            rw [diagReal_mul_matrix_mul_diagReal_apply]
            by_cases heq : W₂ ∩ Ac = W ∩ Ac
            · simp only [φSum, Sum.elim_inr, β, h0, heq, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
                projMatrix_mul_matrix_mul_projMatrix_apply]
              by_cases hx : x ∈ Ac
              · by_cases hy : y ∈ Ac
                · simp only [hx, hy, and_self, ↓reduceIte]
                  have hsq : (Real.sqrt (Φt.heavyLaw W₂ / PAc (W ∩ Ac)) : ℂ) *
                      (Real.sqrt (Φt.heavyLaw W₂ / PAc (W ∩ Ac)) : ℂ) =
                      ((Φt.heavyLaw W₂ / PAc (W ∩ Ac) : ℝ) : ℂ) := by
                    exact_mod_cast Real.mul_self_sqrt (div_nonneg (Φt.heavyLaw_nonneg W₂)
                      (marginalLaw_nonneg Φt.heavyLaw Φt.heavyLaw_nonneg Ac _))
                  dsimp only [PAc, Φt, Ac, ΓSum] at hsq ⊢
                  rw [mul_right_comm, hsq]; rfl
                · simp [hx, hy]
              · simp [hx]
            · simp [φSum, β, h0, heq]
      refine ⟨hEqM ▸ hDM, ?_⟩
      intro hU x hxW y
      rw [Matrix.add_apply]
      have h1 : (if PA (W ∩ A) = 0 then (0 : Matrix (Torus d L) (Torus d L) ℂ) else
          ∑ W₁, if W₁ ∩ A = W ∩ A then ((f.heavyLaw W₁ / PA (W ∩ A) : ℝ) : ℂ) •
            (projMatrix Aint * f.dm W₁ * projMatrix Aint) else 0) x y = 0 := by
        split_ifs with h0
        · rfl
        · simp only [Matrix.sum_apply]
          refine Finset.sum_eq_zero fun W₁ _ => ?_
          split_ifs with heq
          · simp only [Matrix.smul_apply, smul_eq_mul, projMatrix_mul_matrix_mul_projMatrix_apply]
            by_cases hxint : x ∈ Aint
            · have hxA : x ∈ W ∩ A := Finset.mem_inter.mpr ⟨hxW, hAint_sub hxint⟩
              have hxW1 : x ∈ W₁ := (Finset.mem_inter.mp (heq.symm ▸ hxA)).1
              simp [(f.dm_admissible W₁).2 hU x hxW1 y]
            · simp [hxint]
          · rfl
      have h2 : (if PAc (W ∩ Ac) = 0 then (0 : Matrix (Torus d L) (Torus d L) ℂ) else
          ∑ W₂, if W₂ ∩ Ac = W ∩ Ac then ((Φt.heavyLaw W₂ / PAc (W ∩ Ac) : ℝ) : ℂ) •
            (projMatrix Ac * Φt.dm W₂ * projMatrix Ac) else 0) x y = 0 := by
        split_ifs with h0
        · rfl
        · simp only [Matrix.sum_apply]
          refine Finset.sum_eq_zero fun W₂ _ => ?_
          split_ifs with heq
          · simp only [Matrix.smul_apply, smul_eq_mul, projMatrix_mul_matrix_mul_projMatrix_apply]
            by_cases hxAc : x ∈ Ac
            · have hx' : x ∈ W ∩ Ac := Finset.mem_inter.mpr ⟨hxW, hxAc⟩
              have hxW2 : x ∈ W₂ := (Finset.mem_inter.mp (heq.symm ▸ hx')).1
              simp [(Φt.dm_admissible W₂).2 hU x hxW2 y]
            · simp [hxAc]
          · rfl
      rw [h1, h2, add_zero] }

set_option maxHeartbeats 800000 in
private lemma freeEnergyFunc_gluedStateH_avg_t_le {d L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (hEnt : MatrixEntropyInput d) {U : Repulsion} {T : ℝ} (hT : 0 < T) (μ μL : ℝ)
    (A : Finset (Torus d L)) (hA : A ≠ Finset.univ) (f Φ : State d L U) :
    let Ac : Finset (Torus d L) := Finset.univ \ A
    let N : ℝ := ((L ^ d : ℕ) : ℝ)
    (∑ t : Torus d L, freeEnergyFunc d L U T μ μL (gluedStateH A hA f Φ t)) / N ≤
      localFh d L U T μ μL A f +
      ((Ac.card : ℝ) / N) * freeEnergyFunc d L U T μ μL Φ +
      (bdryCard A : ℝ) * elecDensityFinite Φ := by
  intro Ac N
  have hN : 0 < N := torus_card_pos d L
  let Aint : Finset (Torus d L) := Finset.univ.filter fun x => 2 ≤ distToComp A x
  have hdisj : Disjoint A Ac := Finset.disjoint_sdiff
  have huniv : A ∪ Ac = Finset.univ := by ext x; simp [Ac]
  have hAint_sub : Aint ⊆ A := by
    intro x hx
    simp only [Aint, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    by_contra hnot
    have := (distToComp_eq_zero_iff hA x).mpr hnot
    omega
  -- Per-t bound on freeEnergyFunc (gluedStateH A hA f Φ t)
  have hper_t : ∀ t : Torus d L,
      let Φt := translateState Φ t
      freeEnergyFunc d L U T μ μL (gluedStateH A hA f Φ t) ≤
        localFh d L U T μ μL A f +
        (∑ W₂, Φt.heavyLaw W₂ *
          (elecEnergy U μ W₂ (projMatrix Ac * Φt.dm W₂ * projMatrix Ac) -
            T * ((projMatrix Ac * opBinEnt (Φt.dm W₂)).trace).re -
            μL * ((W₂ ∩ Ac).card : ℝ))) -
        T * shannonEnt (marginalLaw Φt.heavyLaw Ac) := by
    intro t Φt
    let Ξ := gluedStateH A hA f Φ t
    let PA := marginalLaw f.heavyLaw A
    let PAc := marginalLaw Φt.heavyLaw Ac
    have hPA_sum : ∑ U, PA U = 1 := marginalLaw_sum f.heavyLaw f.heavyLaw_sum A
    have hPAc_sum : ∑ V, PAc V = 1 := marginalLaw_sum Φt.heavyLaw Φt.heavyLaw_sum Ac
    have hShan : shannonEnt Ξ.heavyLaw = shannonEnt PA + shannonEnt PAc := by
      have h := (shannonEnt_product_disjoint hdisj PA PAc
        (marginalLaw_eq_zero_of_not_subset f.heavyLaw A)
        (marginalLaw_eq_zero_of_not_subset Φt.heavyLaw Ac)
        hPA_sum hPAc_sum).2
      simpa [Ξ, gluedStateH, huniv] using h
    -- Per-W entropy lower bound via opBinEnt_trace_jensen_fintype
    have hEntW : ∀ W : Finset (Torus d L), Ξ.heavyLaw W ≠ 0 →
        (∑ W₁, if W₁ ∩ A = W ∩ A then
            (f.heavyLaw W₁ / PA (W ∩ A)) * ((projMatrix Aint * opBinEnt (f.dm W₁)).trace).re else 0) +
        (∑ W₂, if W₂ ∩ Ac = W ∩ Ac then
            (Φt.heavyLaw W₂ / PAc (W ∩ Ac)) * ((projMatrix Ac * opBinEnt (Φt.dm W₂)).trace).re else 0) ≤
        trBinEnt (Ξ.dm W) := by
      intro W hWne
      have hPA_ne : PA (W ∩ A) ≠ 0 := left_ne_zero_of_mul hWne
      have hPAc_ne : PAc (W ∩ Ac) ≠ 0 := right_ne_zero_of_mul hWne
      have hPA_pos : 0 < PA (W ∩ A) :=
        lt_of_le_of_ne (marginalLaw_nonneg f.heavyLaw f.heavyLaw_nonneg A _) (Ne.symm hPA_ne)
      have hPAc_pos : 0 < PAc (W ∩ Ac) :=
        lt_of_le_of_ne (marginalLaw_nonneg Φt.heavyLaw Φt.heavyLaw_nonneg Ac _) (Ne.symm hPAc_ne)
      let ι := Finset (Torus d L) ⊕ Finset (Torus d L) ⊕ Unit
      let φI : ι → Torus d L → ℝ :=
        Sum.elim
          (fun W₁ x => if x ∈ Aint then
            Real.sqrt (if W₁ ∩ A = W ∩ A then f.heavyLaw W₁ / PA (W ∩ A) else 0) else 0)
          (Sum.elim
            (fun W₂ x => if x ∈ Ac then
              Real.sqrt (if W₂ ∩ Ac = W ∩ Ac then Φt.heavyLaw W₂ / PAc (W ∩ Ac) else 0) else 0)
            (fun _ x => if x ∈ A \ Aint then 1 else 0))
      let ΓI : ι → Matrix (Torus d L) (Torus d L) ℂ :=
        Sum.elim f.dm (Sum.elim Φt.dm (fun _ => 0))
      have hsum1 : ∀ x : Torus d L, ∑ i : ι, (φI i x) ^ 2 = 1 := by
        intro x
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        by_cases hxint : x ∈ Aint
        · have hxAc : x ∉ Ac := fun h => (Finset.mem_sdiff.mp h).2 (hAint_sub hxint)
          have hxdiff : x ∉ A \ Aint := fun h => (Finset.mem_sdiff.mp h).2 hxint
          simp only [φI, Sum.elim_inl, Sum.elim_inr, hxint, hxAc, hxdiff, ↓reduceIte,
            zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, add_zero]
          calc ∑ W₁, (Real.sqrt (if W₁ ∩ A = W ∩ A then f.heavyLaw W₁ / PA (W ∩ A) else 0)) ^ 2
              = ∑ W₁, (if W₁ ∩ A = W ∩ A then f.heavyLaw W₁ / PA (W ∩ A) else 0) :=
                Finset.sum_congr rfl fun W₁ _ => Real.sq_sqrt (by
                  split_ifs
                  · exact div_nonneg (f.heavyLaw_nonneg W₁) hPA_pos.le
                  · exact le_rfl)
            _ = (∑ W₁, if W₁ ∩ A = W ∩ A then f.heavyLaw W₁ else 0) / PA (W ∩ A) := by
                rw [Finset.sum_div]; refine Finset.sum_congr rfl fun W₁ _ => by split_ifs <;> simp
            _ = 1 := div_self hPA_ne
        · by_cases hxAc : x ∈ Ac
          · have hxdiff : x ∉ A \ Aint := fun h => (Finset.mem_sdiff.mp hxAc).2 (Finset.mem_sdiff.mp h).1
            simp only [φI, Sum.elim_inl, Sum.elim_inr, hxint, hxAc, hxdiff, ↓reduceIte,
              zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, zero_add, add_zero]
            calc ∑ W₂, (Real.sqrt (if W₂ ∩ Ac = W ∩ Ac then Φt.heavyLaw W₂ / PAc (W ∩ Ac) else 0)) ^ 2
                = ∑ W₂, (if W₂ ∩ Ac = W ∩ Ac then Φt.heavyLaw W₂ / PAc (W ∩ Ac) else 0) :=
                  Finset.sum_congr rfl fun W₂ _ => Real.sq_sqrt (by
                    split_ifs
                    · exact div_nonneg (Φt.heavyLaw_nonneg W₂) hPAc_pos.le
                    · exact le_rfl)
              _ = (∑ W₂, if W₂ ∩ Ac = W ∩ Ac then Φt.heavyLaw W₂ else 0) / PAc (W ∩ Ac) := by
                  rw [Finset.sum_div]; refine Finset.sum_congr rfl fun W₂ _ => by split_ifs <;> simp
              _ = 1 := div_self hPAc_ne
          · have hxA : x ∈ A := by
              by_contra hnot; exact hxAc (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩)
            have hxdiff : x ∈ A \ Aint := Finset.mem_sdiff.mpr ⟨hxA, hxint⟩
            simp only [φI, Sum.elim_inl, Sum.elim_inr, hxint, hxAc, hxdiff, ↓reduceIte,
              zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, zero_add,
              Finset.univ_unique, Finset.sum_singleton, one_pow]
      have hj := opBinEnt_trace_jensen_fintype hL hEnt φI ΓI hsum1 (fun i => by
        rcases i with W₁ | (W₂ | _)
        · exact (f.dm_admissible W₁).1
        · exact (Φt.dm_admissible W₂).1
        · exact isOneParticleDM_zero)
      have hRhs : ∑ i : ι, diagReal (φI i) * ΓI i * diagReal (φI i) = Ξ.dm W := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [ΓI, Sum.elim_inl, Sum.elim_inr, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
        have hPA_ne' : marginalLaw f.heavyLaw A (W ∩ A) ≠ 0 := hPA_ne
        have hPAc_ne' : marginalLaw (translateState Φ t).heavyLaw (Finset.univ \ A) (W ∩ (Finset.univ \ A)) ≠ 0 := hPAc_ne
        simp only [Ξ, gluedStateH, hPA_ne', hPAc_ne', ↓reduceIte]
        congr 1
        · refine Finset.sum_congr rfl fun W₁ _ => ?_
          ext x y
          rw [diagReal_mul_matrix_mul_diagReal_apply]
          by_cases heq : W₁ ∩ A = W ∩ A
          · simp only [φI, Sum.elim_inl, heq, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
              projMatrix_mul_matrix_mul_projMatrix_apply]
            by_cases hx : x ∈ Aint
            · by_cases hy : y ∈ Aint
              · have hx' : x ∈ Finset.univ.filter fun z => 2 ≤ distToComp A z := hx
                have hy' : y ∈ Finset.univ.filter fun z => 2 ≤ distToComp A z := hy
                simp only [hx, hy, hx', hy', and_self, ↓reduceIte]
                have hsq : (Real.sqrt (f.heavyLaw W₁ / PA (W ∩ A)) : ℂ) *
                    (Real.sqrt (f.heavyLaw W₁ / PA (W ∩ A)) : ℂ) =
                    ((f.heavyLaw W₁ / PA (W ∩ A) : ℝ) : ℂ) := by
                  exact_mod_cast Real.mul_self_sqrt (div_nonneg (f.heavyLaw_nonneg W₁) hPA_pos.le)
                dsimp only [PA] at hsq ⊢
                rw [mul_right_comm, hsq]
              · have hy' : y ∉ Finset.univ.filter fun z => 2 ≤ distToComp A z := hy
                simp [hx, hy, hy']
            · have hx' : x ∉ Finset.univ.filter fun z => 2 ≤ distToComp A z := hx
              simp [hx, hx']
          · simp [φI, heq]
        · refine Finset.sum_congr rfl fun W₂ _ => ?_
          ext x y
          rw [diagReal_mul_matrix_mul_diagReal_apply]
          by_cases heq : W₂ ∩ Ac = W ∩ Ac
          · have heq' : W₂ ∩ (Finset.univ \ A) = W ∩ (Finset.univ \ A) := heq
            simp only [φI, Sum.elim_inr, Sum.elim_inl, heq, heq', ↓reduceIte, Matrix.smul_apply,
              smul_eq_mul, projMatrix_mul_matrix_mul_projMatrix_apply]
            by_cases hx : x ∈ Ac
            · by_cases hy : y ∈ Ac
              · have hx' : x ∈ Finset.univ \ A := hx
                have hy' : y ∈ Finset.univ \ A := hy
                simp only [hx, hy, hx', hy', and_self, ↓reduceIte]
                have hsq : (Real.sqrt (Φt.heavyLaw W₂ / PAc (W ∩ Ac)) : ℂ) *
                    (Real.sqrt (Φt.heavyLaw W₂ / PAc (W ∩ Ac)) : ℂ) =
                    ((Φt.heavyLaw W₂ / PAc (W ∩ Ac) : ℝ) : ℂ) := by
                  exact_mod_cast Real.mul_self_sqrt (div_nonneg (Φt.heavyLaw_nonneg W₂) hPAc_pos.le)
                dsimp only [PAc, Φt, Ac] at hsq ⊢
                rw [mul_right_comm, hsq]
              · have hy' : y ∉ Finset.univ \ A := hy
                simp [hx, hy, hy']
            · have hx' : x ∉ Finset.univ \ A := hx
              simp [hx, hx']
          · have heq' : ¬ W₂ ∩ (Finset.univ \ A) = W ∩ (Finset.univ \ A) := heq
            by_cases hx : x ∈ Ac <;> by_cases hy : y ∈ Ac <;>
              simp [φI, Sum.elim_inr, Sum.elim_inl, heq, heq', hx, hy]
      have hLhs : ∑ i : ι, ((diagReal (φI i) * opBinEnt (ΓI i) * diagReal (φI i)).trace).re =
          (∑ W₁, if W₁ ∩ A = W ∩ A then
            (f.heavyLaw W₁ / PA (W ∩ A)) * ((projMatrix Aint * opBinEnt (f.dm W₁)).trace).re else 0) +
          (∑ W₂, if W₂ ∩ Ac = W ∩ Ac then
            (Φt.heavyLaw W₂ / PAc (W ∩ Ac)) * ((projMatrix Ac * opBinEnt (Φt.dm W₂)).trace).re else 0) := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [ΓI, Sum.elim_inl, Sum.elim_inr, opBinEnt_zero_eq, mul_zero, zero_mul,
          Matrix.trace_zero, Complex.zero_re, Finset.sum_const_zero, add_zero]
        congr 1
        · refine Finset.sum_congr rfl fun W₁ _ => ?_
          rw [diagReal_mul_trace_re, projMatrix_mul_trace_re]
          by_cases heq : W₁ ∩ A = W ∩ A
          · simp only [φI, Sum.elim_inl, heq, ↓reduceIte, Finset.mul_sum]
            rw [← Finset.sum_subset (Finset.subset_univ Aint)]
            · refine Finset.sum_congr rfl fun x hx => by
                simp only [hx, ↓reduceIte, Real.sq_sqrt (div_nonneg (f.heavyLaw_nonneg W₁) hPA_pos.le)]
            · intro x _ hx; simp [hx]
          · simp [φI, heq]
        · refine Finset.sum_congr rfl fun W₂ _ => ?_
          rw [diagReal_mul_trace_re, projMatrix_mul_trace_re]
          by_cases heq : W₂ ∩ Ac = W ∩ Ac
          · simp only [φI, Sum.elim_inr, Sum.elim_inl, heq, ↓reduceIte, Finset.mul_sum]
            rw [← Finset.sum_subset (Finset.subset_univ Ac)]
            · refine Finset.sum_congr rfl fun x hx => by
                simp only [hx, ↓reduceIte, Real.sq_sqrt (div_nonneg (Φt.heavyLaw_nonneg W₂) hPAc_pos.le)]
            · intro x _ hx; simp [hx]
          · simp only [φI, Sum.elim_inr, Sum.elim_inl, heq, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0),
              Real.sqrt_zero, ite_self, zero_mul, Finset.sum_const_zero]
      rw [hLhs, hRhs] at hj
      exact hj
    -- Helper: sum of elecEnergy, trBinEnt, and μL |W| over W
    have hElecSum : ∑ W, Ξ.heavyLaw W * elecEnergy U μ W (Ξ.dm W) =
        (∑ W₁, f.heavyLaw W₁ * elecEnergy U μ W₁ (projMatrix Aint * f.dm W₁ * projMatrix Aint)) +
        (∑ W₂, Φt.heavyLaw W₂ * elecEnergy U μ W₂ (projMatrix Ac * Φt.dm W₂ * projMatrix Ac)) := by
      have hW_elec : ∀ W, Ξ.heavyLaw W * elecEnergy U μ W (Ξ.dm W) =
          PAc (W ∩ Ac) * (∑ W₁, if W₁ ∩ A = W ∩ A then
            f.heavyLaw W₁ * elecEnergy U μ W₁ (projMatrix Aint * f.dm W₁ * projMatrix Aint) else 0) +
          PA (W ∩ A) * (∑ W₂, if W₂ ∩ Ac = W ∩ Ac then
            Φt.heavyLaw W₂ * elecEnergy U μ W₂ (projMatrix Ac * Φt.dm W₂ * projMatrix Ac) else 0) := by
        intro W
        by_cases hPA0 : PA (W ∩ A) = 0
        · have hzero1 : ∀ W₁, W₁ ∩ A = W ∩ A → f.heavyLaw W₁ = 0 := fun W₁ heq => by
            have := (Finset.sum_eq_zero_iff_of_nonneg (fun W' _ => by
              split_ifs; exact f.heavyLaw_nonneg W'; exact le_rfl)).mp hPA0 W₁ (Finset.mem_univ W₁)
            simpa [heq] using this
          have hs1 : (∑ W₁, if W₁ ∩ A = W ∩ A then
              f.heavyLaw W₁ * elecEnergy U μ W₁ (projMatrix Aint * f.dm W₁ * projMatrix Aint) else 0) = 0 :=
            Finset.sum_eq_zero fun W₁ _ => by split_ifs with h; simp [hzero1 W₁ h]; rfl
          have hPA0' : marginalLaw f.heavyLaw A (W ∩ A) = 0 := hPA0
          simp [Ξ, gluedStateH, hPA0, hPA0', hs1]
        by_cases hPAc0 : PAc (W ∩ Ac) = 0
        · have hzero2 : ∀ W₂, W₂ ∩ Ac = W ∩ Ac → Φt.heavyLaw W₂ = 0 := fun W₂ heq => by
            have := (Finset.sum_eq_zero_iff_of_nonneg (fun W' _ => by
              split_ifs; exact Φt.heavyLaw_nonneg W'; exact le_rfl)).mp hPAc0 W₂ (Finset.mem_univ W₂)
            simpa [heq] using this
          have hs2 : (∑ W₂, if W₂ ∩ Ac = W ∩ Ac then
              Φt.heavyLaw W₂ * elecEnergy U μ W₂ (projMatrix Ac * Φt.dm W₂ * projMatrix Ac) else 0) = 0 :=
            Finset.sum_eq_zero fun W₂ _ => by split_ifs with h; simp [hzero2 W₂ h]; rfl
          have hPAc0' : marginalLaw (translateState Φ t).heavyLaw (Finset.univ \ A) (W ∩ (Finset.univ \ A)) = 0 := hPAc0
          simp [Ξ, gluedStateH, hPAc0, hPAc0', hs2]
        have hPA0' : marginalLaw f.heavyLaw A (W ∩ A) ≠ 0 := hPA0
        have hPAc0' : marginalLaw (translateState Φ t).heavyLaw (Finset.univ \ A) (W ∩ (Finset.univ \ A)) ≠ 0 := hPAc0
        have hdmW : Ξ.dm W =
            (∑ W₁, if W₁ ∩ A = W ∩ A then
              ((f.heavyLaw W₁ / PA (W ∩ A) : ℝ) : ℂ) • (projMatrix Aint * f.dm W₁ * projMatrix Aint) else 0) +
            (∑ W₂, if W₂ ∩ Ac = W ∩ Ac then
              ((Φt.heavyLaw W₂ / PAc (W ∩ Ac) : ℝ) : ℂ) • (projMatrix Ac * Φt.dm W₂ * projMatrix Ac) else 0) := by
          simp [Ξ, gluedStateH, hPA0', hPAc0', PA, PAc, Ac, Aint, Φt]
        rw [hdmW, elecEnergy_add, elecEnergy_sum, elecEnergy_sum]
        have hEq1 : ∀ W₁, W₁ ∩ A = W ∩ A →
            elecEnergy U μ W (projMatrix Aint * f.dm W₁ * projMatrix Aint) =
              elecEnergy U μ W₁ (projMatrix Aint * f.dm W₁ * projMatrix Aint) := by
          intro W₁ heq
          cases U with
          | infinite => rfl
          | finite u =>
            simp only [elecEnergy]
            congr 2
            have hI : W ∩ Aint = W₁ ∩ Aint := by
              have hAint : A ∩ Aint = Aint := Finset.inter_eq_right.mpr hAint_sub
              calc W ∩ Aint = (W ∩ A) ∩ Aint := by rw [Finset.inter_assoc, hAint]
                _ = (W₁ ∩ A) ∩ Aint := by rw [heq]
                _ = W₁ ∩ Aint := by rw [Finset.inter_assoc, hAint]
            calc ∑ x ∈ W, ((projMatrix Aint * f.dm W₁ * projMatrix Aint) x x).re
                = ∑ x ∈ W ∩ Aint, ((projMatrix Aint * f.dm W₁ * projMatrix Aint) x x).re :=
                  (Finset.sum_subset Finset.inter_subset_left fun x hx hnot => by
                    have hxA : x ∉ Aint := fun h => hnot (Finset.mem_inter.mpr ⟨hx, h⟩)
                    simp [projMatrix_mul_matrix_mul_projMatrix_apply, hxA]).symm
              _ = ∑ x ∈ W₁ ∩ Aint, ((projMatrix Aint * f.dm W₁ * projMatrix Aint) x x).re := by rw [hI]
              _ = ∑ x ∈ W₁, ((projMatrix Aint * f.dm W₁ * projMatrix Aint) x x).re :=
                  Finset.sum_subset Finset.inter_subset_left fun x hx hnot => by
                    have hxA : x ∉ Aint := fun h => hnot (Finset.mem_inter.mpr ⟨hx, h⟩)
                    simp [projMatrix_mul_matrix_mul_projMatrix_apply, hxA]
        have hEq2 : ∀ W₂, W₂ ∩ Ac = W ∩ Ac →
            elecEnergy U μ W (projMatrix Ac * Φt.dm W₂ * projMatrix Ac) =
              elecEnergy U μ W₂ (projMatrix Ac * Φt.dm W₂ * projMatrix Ac) := by
          intro W₂ heq
          cases U with
          | infinite => rfl
          | finite u =>
            simp only [elecEnergy]
            congr 2
            calc ∑ x ∈ W, ((projMatrix Ac * Φt.dm W₂ * projMatrix Ac) x x).re
                = ∑ x ∈ W ∩ Ac, ((projMatrix Ac * Φt.dm W₂ * projMatrix Ac) x x).re :=
                  (Finset.sum_subset Finset.inter_subset_left fun x hx hnot => by
                    have hxA : x ∉ Ac := fun h => hnot (Finset.mem_inter.mpr ⟨hx, h⟩)
                    simp [projMatrix_mul_matrix_mul_projMatrix_apply, hxA]).symm
              _ = ∑ x ∈ W₂ ∩ Ac, ((projMatrix Ac * Φt.dm W₂ * projMatrix Ac) x x).re := by rw [heq]
              _ = ∑ x ∈ W₂, ((projMatrix Ac * Φt.dm W₂ * projMatrix Ac) x x).re :=
                  Finset.sum_subset Finset.inter_subset_left fun x hx hnot => by
                    have hxA : x ∉ Ac := fun h => hnot (Finset.mem_inter.mpr ⟨hx, h⟩)
                    simp [projMatrix_mul_matrix_mul_projMatrix_apply, hxA]
        have hP : Ξ.heavyLaw W = PA (W ∩ A) * PAc (W ∩ Ac) := rfl
        rw [hP, mul_add]
        congr 1
        · rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun W₁ _ => ?_
          split_ifs with heq
          · rw [elecEnergy_smul, hEq1 W₁ heq]; field_simp [hPA0]
          · simp [elecEnergy_zero]
        · rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun W₂ _ => ?_
          split_ifs with heq
          · rw [elecEnergy_smul, hEq2 W₂ heq]; field_simp [hPAc0]
          · simp [elecEnergy_zero]
      simp_rw [hW_elec, Finset.sum_add_distrib]
      congr 1
      · rw [sum_powerset_disjoint_union hdisj _ (fun W hW => by exfalso; exact hW (by rw [huniv]; exact Finset.subset_univ W))]
        have hInter : ∀ S₁ ∈ A.powerset, ∀ S₂ ∈ Ac.powerset, (S₁ ∪ S₂) ∩ A = S₁ ∧ (S₁ ∪ S₂) ∩ Ac = S₂ := by
          intro S₁ hS₁ S₂ hS₂
          simp only [Finset.mem_powerset] at hS₁ hS₂
          exact ⟨by rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hS₁,
              Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_right hS₂).symm, Finset.union_empty],
            by rw [Finset.union_inter_distrib_right,
              Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hS₁),
              Finset.inter_eq_left.mpr hS₂, Finset.empty_union]⟩
        calc ∑ S₁ ∈ A.powerset, ∑ S₂ ∈ Ac.powerset, PAc ((S₁ ∪ S₂) ∩ Ac) *
                (∑ W₁, if W₁ ∩ A = (S₁ ∪ S₂) ∩ A then
                  f.heavyLaw W₁ * elecEnergy U μ W₁ (projMatrix Aint * f.dm W₁ * projMatrix Aint) else 0)
            = ∑ S₁ ∈ A.powerset, (∑ S₂ ∈ Ac.powerset, PAc S₂) *
                (∑ W₁, if W₁ ∩ A = S₁ then
                  f.heavyLaw W₁ * elecEnergy U μ W₁ (projMatrix Aint * f.dm W₁ * projMatrix Aint) else 0) := by
              refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun S₂ hS₂ => by rw [(hInter S₁ hS₁ S₂ hS₂).1, (hInter S₁ hS₁ S₂ hS₂).2]
          _ = ∑ S₁ ∈ A.powerset, ∑ W₁, if W₁ ∩ A = S₁ then
                f.heavyLaw W₁ * elecEnergy U μ W₁ (projMatrix Aint * f.dm W₁ * projMatrix Aint) else 0 := by
              have hV1 : ∑ S₂ ∈ Ac.powerset, PAc S₂ = 1 := by
                rw [← hPAc_sum]
                exact Finset.sum_subset (Finset.subset_univ _) fun S₂ _ hS₂ =>
                  marginalLaw_eq_zero_of_not_subset _ _ _ (Finset.mem_powerset.not.mp hS₂)
              simp [hV1]
          _ = ∑ W₁, f.heavyLaw W₁ * elecEnergy U μ W₁ (projMatrix Aint * f.dm W₁ * projMatrix Aint) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun W₁ _ => by
                rw [Finset.sum_ite_eq, if_pos (Finset.mem_powerset.mpr Finset.inter_subset_right)]
      · rw [sum_powerset_disjoint_union hdisj _ (fun W hW => by exfalso; exact hW (by rw [huniv]; exact Finset.subset_univ W))]
        have hInter : ∀ S₁ ∈ A.powerset, ∀ S₂ ∈ Ac.powerset, (S₁ ∪ S₂) ∩ A = S₁ ∧ (S₁ ∪ S₂) ∩ Ac = S₂ := by
          intro S₁ hS₁ S₂ hS₂
          simp only [Finset.mem_powerset] at hS₁ hS₂
          exact ⟨by rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hS₁,
              Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_right hS₂).symm, Finset.union_empty],
            by rw [Finset.union_inter_distrib_right,
              Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hS₁),
              Finset.inter_eq_left.mpr hS₂, Finset.empty_union]⟩
        calc ∑ S₁ ∈ A.powerset, ∑ S₂ ∈ Ac.powerset, PA ((S₁ ∪ S₂) ∩ A) *
                (∑ W₂, if W₂ ∩ Ac = (S₁ ∪ S₂) ∩ Ac then
                  Φt.heavyLaw W₂ * elecEnergy U μ W₂ (projMatrix Ac * Φt.dm W₂ * projMatrix Ac) else 0)
            = (∑ S₁ ∈ A.powerset, PA S₁) * ∑ S₂ ∈ Ac.powerset,
                (∑ W₂, if W₂ ∩ Ac = S₂ then
                  Φt.heavyLaw W₂ * elecEnergy U μ W₂ (projMatrix Ac * Φt.dm W₂ * projMatrix Ac) else 0) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun S₂ hS₂ => by rw [(hInter S₁ hS₁ S₂ hS₂).1, (hInter S₁ hS₁ S₂ hS₂).2]
          _ = ∑ S₂ ∈ Ac.powerset, ∑ W₂, if W₂ ∩ Ac = S₂ then
                Φt.heavyLaw W₂ * elecEnergy U μ W₂ (projMatrix Ac * Φt.dm W₂ * projMatrix Ac) else 0 := by
              have hU1 : ∑ S₁ ∈ A.powerset, PA S₁ = 1 := by
                rw [← hPA_sum]
                exact Finset.sum_subset (Finset.subset_univ _) fun S₁ _ hS₁ =>
                  marginalLaw_eq_zero_of_not_subset _ _ _ (Finset.mem_powerset.not.mp hS₁)
              simp [hU1]
          _ = ∑ W₂, Φt.heavyLaw W₂ * elecEnergy U μ W₂ (projMatrix Ac * Φt.dm W₂ * projMatrix Ac) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun W₂ _ => by
                rw [Finset.sum_ite_eq, if_pos (Finset.mem_powerset.mpr Finset.inter_subset_right)]
    -- Heavy count sum
    have hCardSum : ∑ W, Ξ.heavyLaw W * (W.card : ℝ) =
        (∑ W₁, f.heavyLaw W₁ * ((W₁ ∩ A).card : ℝ)) +
        (∑ W₂, Φt.heavyLaw W₂ * ((W₂ ∩ Ac).card : ℝ)) := by
      have hsplit : ∀ W : Finset (Torus d L), (W.card : ℝ) = ((W ∩ A).card : ℝ) + ((W ∩ Ac).card : ℝ) := by
        intro W
        have hu : W = (W ∩ A) ∪ (W ∩ Ac) := by rw [← Finset.inter_union_distrib_left, huniv, Finset.inter_univ]
        have hd : Disjoint (W ∩ A) (W ∩ Ac) := hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
        conv_lhs => rw [hu, Finset.card_union_of_disjoint hd]
        push_cast; rfl
      have hsplit_sum : ∑ W : Finset (Torus d L), Ξ.heavyLaw W * (W.card : ℝ) =
          (∑ W, Ξ.heavyLaw W * ((W ∩ A).card : ℝ)) +
          (∑ W, Ξ.heavyLaw W * ((W ∩ Ac).card : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun W _ => by rw [hsplit W, mul_add]
      rw [hsplit_sum]
      congr 1
      · rw [sum_powerset_disjoint_union hdisj _ (fun W hW => by exfalso; exact hW (by rw [huniv]; exact Finset.subset_univ W))]
        have hInter : ∀ S₁ ∈ A.powerset, ∀ S₂ ∈ Ac.powerset, (S₁ ∪ S₂) ∩ A = S₁ ∧ (S₁ ∪ S₂) ∩ Ac = S₂ := by
          intro S₁ hS₁ S₂ hS₂
          simp only [Finset.mem_powerset] at hS₁ hS₂
          exact ⟨by rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hS₁,
              Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_right hS₂).symm, Finset.union_empty],
            by rw [Finset.union_inter_distrib_right,
              Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hS₁),
              Finset.inter_eq_left.mpr hS₂, Finset.empty_union]⟩
        have hV1 : ∑ S₂ ∈ Ac.powerset, PAc S₂ = 1 := by
          rw [← hPAc_sum]
          exact Finset.sum_subset (Finset.subset_univ _) fun S₂ _ hS₂ =>
            marginalLaw_eq_zero_of_not_subset _ _ _ (Finset.mem_powerset.not.mp hS₂)
        calc ∑ S₁ ∈ A.powerset, ∑ S₂ ∈ Ac.powerset, Ξ.heavyLaw (S₁ ∪ S₂) * (((S₁ ∪ S₂) ∩ A).card : ℝ)
            = ∑ S₁ ∈ A.powerset, (∑ S₂ ∈ Ac.powerset, PAc S₂) * (PA S₁ * (S₁.card : ℝ)) := by
              refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun S₂ hS₂ => ?_
              simp only [Ξ, gluedStateH, PA, PAc, Φt, Ac, (hInter S₁ hS₁ S₂ hS₂).1,
                (hInter S₁ hS₁ S₂ hS₂).2]; ring
          _ = ∑ S₁ ∈ A.powerset, PA S₁ * (S₁.card : ℝ) := by simp [hV1]
          _ = ∑ W₁, f.heavyLaw W₁ * ((W₁ ∩ A).card : ℝ) := by
              simp only [PA, marginalLaw, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun W₁ _ => by
                simp only [ite_mul, zero_mul]
                rw [Finset.sum_ite_eq]; simp [Finset.mem_powerset]
      · rw [sum_powerset_disjoint_union hdisj _ (fun W hW => by exfalso; exact hW (by rw [huniv]; exact Finset.subset_univ W))]
        have hInter : ∀ S₁ ∈ A.powerset, ∀ S₂ ∈ Ac.powerset, (S₁ ∪ S₂) ∩ A = S₁ ∧ (S₁ ∪ S₂) ∩ Ac = S₂ := by
          intro S₁ hS₁ S₂ hS₂
          simp only [Finset.mem_powerset] at hS₁ hS₂
          exact ⟨by rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hS₁,
              Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_right hS₂).symm, Finset.union_empty],
            by rw [Finset.union_inter_distrib_right,
              Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hS₁),
              Finset.inter_eq_left.mpr hS₂, Finset.empty_union]⟩
        have hU1 : ∑ S₁ ∈ A.powerset, PA S₁ = 1 := by
          rw [← hPA_sum]
          exact Finset.sum_subset (Finset.subset_univ _) fun S₁ _ hS₁ =>
            marginalLaw_eq_zero_of_not_subset _ _ _ (Finset.mem_powerset.not.mp hS₁)
        calc ∑ S₁ ∈ A.powerset, ∑ S₂ ∈ Ac.powerset, Ξ.heavyLaw (S₁ ∪ S₂) * (((S₁ ∪ S₂) ∩ Ac).card : ℝ)
            = (∑ S₁ ∈ A.powerset, PA S₁) * ∑ S₂ ∈ Ac.powerset, PAc S₂ * (S₂.card : ℝ) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun S₂ hS₂ => ?_
              simp only [Ξ, gluedStateH, PA, PAc, Φt, Ac, (hInter S₁ hS₁ S₂ hS₂).1,
                (hInter S₁ hS₁ S₂ hS₂).2]; ring
          _ = ∑ S₂ ∈ Ac.powerset, PAc S₂ * (S₂.card : ℝ) := by simp [hU1]
          _ = ∑ W₂, Φt.heavyLaw W₂ * ((W₂ ∩ Ac).card : ℝ) := by
              simp only [PAc, marginalLaw, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun W₂ _ => by
                simp only [ite_mul, zero_mul]
                rw [Finset.sum_ite_eq]; simp [Finset.mem_powerset]
    -- Operator entropy sum
    have hEntSum : (∑ W₁, f.heavyLaw W₁ * ((projMatrix Aint * opBinEnt (f.dm W₁)).trace).re) +
        (∑ W₂, Φt.heavyLaw W₂ * ((projMatrix Ac * opBinEnt (Φt.dm W₂)).trace).re) ≤
        ∑ W, Ξ.heavyLaw W * trBinEnt (Ξ.dm W) := by
      have hterm : ∀ W,
          PAc (W ∩ Ac) * (∑ W₁, if W₁ ∩ A = W ∩ A then
            f.heavyLaw W₁ * ((projMatrix Aint * opBinEnt (f.dm W₁)).trace).re else 0) +
          PA (W ∩ A) * (∑ W₂, if W₂ ∩ Ac = W ∩ Ac then
            Φt.heavyLaw W₂ * ((projMatrix Ac * opBinEnt (Φt.dm W₂)).trace).re else 0) ≤
          Ξ.heavyLaw W * trBinEnt (Ξ.dm W) := by
        intro W
        by_cases hWne : Ξ.heavyLaw W = 0
        · rcases mul_eq_zero.mp hWne with hPA0 | hPAc0
          · have hzero1 : ∀ W₁, W₁ ∩ A = W ∩ A → f.heavyLaw W₁ = 0 := fun W₁ heq => by
              have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun W' _ => by
                split_ifs; exact f.heavyLaw_nonneg W'; exact le_rfl)).mp hPA0 W₁ (Finset.mem_univ W₁)
              simp only [heq, ↓reduceIte] at h0; exact h0
            have hs1 : (∑ W₁, if W₁ ∩ A = W ∩ A then
                f.heavyLaw W₁ * ((projMatrix Aint * opBinEnt (f.dm W₁)).trace).re else 0) = 0 :=
              Finset.sum_eq_zero fun W₁ _ => by split_ifs with h; simp [hzero1 W₁ h]; rfl
            have hPA0' : PA (W ∩ A) = 0 := hPA0
            simp [hWne, hPA0', hs1]
          · have hzero2 : ∀ W₂, W₂ ∩ Ac = W ∩ Ac → Φt.heavyLaw W₂ = 0 := fun W₂ heq => by
              have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun W' _ => by
                split_ifs; exact Φt.heavyLaw_nonneg W'; exact le_rfl)).mp hPAc0 W₂ (Finset.mem_univ W₂)
              have heq' : W₂ ∩ (Finset.univ \ A) = W ∩ (Finset.univ \ A) := heq
              simp only [heq', ↓reduceIte] at h0; exact h0
            have hs2 : (∑ W₂, if W₂ ∩ Ac = W ∩ Ac then
                Φt.heavyLaw W₂ * ((projMatrix Ac * opBinEnt (Φt.dm W₂)).trace).re else 0) = 0 :=
              Finset.sum_eq_zero fun W₂ _ => by split_ifs with h; simp [hzero2 W₂ h]; rfl
            have hPAc0' : PAc (W ∩ Ac) = 0 := hPAc0
            rw [hWne, hPAc0', hs2]; simp
        · have hPA_ne : PA (W ∩ A) ≠ 0 := left_ne_zero_of_mul hWne
          have hPAc_ne : PAc (W ∩ Ac) ≠ 0 := right_ne_zero_of_mul hWne
          have hmul := mul_le_mul_of_nonneg_left (hEntW W hWne) (Ξ.heavyLaw_nonneg W)
          refine le_trans (le_of_eq ?_) hmul
          have hP : Ξ.heavyLaw W = PA (W ∩ A) * PAc (W ∩ Ac) := rfl
          rw [hP, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun W₁ _ => by split_ifs <;> [field_simp [hPA_ne]; simp]
          · refine Finset.sum_congr rfl fun W₂ _ => by split_ifs <;> [field_simp [hPAc_ne]; simp]
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun W _ => hterm W
      refine le_trans (le_of_eq ?_) hsum
      rw [Finset.sum_add_distrib]
      congr 1
      · symm
        rw [sum_powerset_disjoint_union hdisj _ (fun W hW => by exfalso; exact hW (by rw [huniv]; exact Finset.subset_univ W))]
        have hInter : ∀ S₁ ∈ A.powerset, ∀ S₂ ∈ Ac.powerset, (S₁ ∪ S₂) ∩ A = S₁ ∧ (S₁ ∪ S₂) ∩ Ac = S₂ := by
          intro S₁ hS₁ S₂ hS₂
          simp only [Finset.mem_powerset] at hS₁ hS₂
          exact ⟨by rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hS₁,
              Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_right hS₂).symm, Finset.union_empty],
            by rw [Finset.union_inter_distrib_right,
              Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hS₁),
              Finset.inter_eq_left.mpr hS₂, Finset.empty_union]⟩
        have hV1 : ∑ S₂ ∈ Ac.powerset, PAc S₂ = 1 := by
          rw [← hPAc_sum]
          exact Finset.sum_subset (Finset.subset_univ _) fun S₂ _ hS₂ =>
            marginalLaw_eq_zero_of_not_subset _ _ _ (Finset.mem_powerset.not.mp hS₂)
        calc ∑ S₁ ∈ A.powerset, ∑ S₂ ∈ Ac.powerset, PAc ((S₁ ∪ S₂) ∩ Ac) *
                (∑ W₁, if W₁ ∩ A = (S₁ ∪ S₂) ∩ A then
                  f.heavyLaw W₁ * ((projMatrix Aint * opBinEnt (f.dm W₁)).trace).re else 0)
            = ∑ S₁ ∈ A.powerset, (∑ S₂ ∈ Ac.powerset, PAc S₂) *
                (∑ W₁, if W₁ ∩ A = S₁ then
                  f.heavyLaw W₁ * ((projMatrix Aint * opBinEnt (f.dm W₁)).trace).re else 0) := by
              refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun S₂ hS₂ => by rw [(hInter S₁ hS₁ S₂ hS₂).1, (hInter S₁ hS₁ S₂ hS₂).2]
          _ = ∑ S₁ ∈ A.powerset, ∑ W₁, if W₁ ∩ A = S₁ then
                f.heavyLaw W₁ * ((projMatrix Aint * opBinEnt (f.dm W₁)).trace).re else 0 := by simp [hV1]
          _ = _ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun W₁ _ => by
                rw [Finset.sum_ite_eq, if_pos (Finset.mem_powerset.mpr Finset.inter_subset_right)]
      · symm
        rw [sum_powerset_disjoint_union hdisj _ (fun W hW => by exfalso; exact hW (by rw [huniv]; exact Finset.subset_univ W))]
        have hInter : ∀ S₁ ∈ A.powerset, ∀ S₂ ∈ Ac.powerset, (S₁ ∪ S₂) ∩ A = S₁ ∧ (S₁ ∪ S₂) ∩ Ac = S₂ := by
          intro S₁ hS₁ S₂ hS₂
          simp only [Finset.mem_powerset] at hS₁ hS₂
          exact ⟨by rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hS₁,
              Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_right hS₂).symm, Finset.union_empty],
            by rw [Finset.union_inter_distrib_right,
              Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hS₁),
              Finset.inter_eq_left.mpr hS₂, Finset.empty_union]⟩
        have hU1 : ∑ S₁ ∈ A.powerset, PA S₁ = 1 := by
          rw [← hPA_sum]
          exact Finset.sum_subset (Finset.subset_univ _) fun S₁ _ hS₁ =>
            marginalLaw_eq_zero_of_not_subset _ _ _ (Finset.mem_powerset.not.mp hS₁)
        calc ∑ S₁ ∈ A.powerset, ∑ S₂ ∈ Ac.powerset, PA ((S₁ ∪ S₂) ∩ A) *
                (∑ W₂, if W₂ ∩ Ac = (S₁ ∪ S₂) ∩ Ac then
                  Φt.heavyLaw W₂ * ((projMatrix Ac * opBinEnt (Φt.dm W₂)).trace).re else 0)
            = (∑ S₁ ∈ A.powerset, PA S₁) * ∑ S₂ ∈ Ac.powerset,
                (∑ W₂, if W₂ ∩ Ac = S₂ then
                  Φt.heavyLaw W₂ * ((projMatrix Ac * opBinEnt (Φt.dm W₂)).trace).re else 0) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun S₂ hS₂ => by rw [(hInter S₁ hS₁ S₂ hS₂).1, (hInter S₁ hS₁ S₂ hS₂).2]
          _ = ∑ S₂ ∈ Ac.powerset, ∑ W₂, if W₂ ∩ Ac = S₂ then
                Φt.heavyLaw W₂ * ((projMatrix Ac * opBinEnt (Φt.dm W₂)).trace).re else 0 := by simp [hU1]
          _ = _ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun W₂ _ => by
                rw [Finset.sum_ite_eq, if_pos (Finset.mem_powerset.mpr Finset.inter_subset_right)]
    -- Combine into freeEnergyFunc ≤ localFh + Φt-part
    simp only [freeEnergyFunc, localFh, hA, ↓reduceIte]
    have hExp1 : ∑ W, Ξ.heavyLaw W *
          (elecEnergy U μ W (Ξ.dm W) - T * trBinEnt (Ξ.dm W) - μL * (W.card : ℝ)) =
        (∑ W, Ξ.heavyLaw W * elecEnergy U μ W (Ξ.dm W)) -
        T * (∑ W, Ξ.heavyLaw W * trBinEnt (Ξ.dm W)) -
        μL * (∑ W, Ξ.heavyLaw W * (W.card : ℝ)) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun W _ => by ring
      · refine Finset.sum_congr rfl fun W _ => by ring
    have hExp2 : ∑ W₁, f.heavyLaw W₁ *
          (elecEnergy U μ W₁ (projMatrix Aint * f.dm W₁ * projMatrix Aint) -
            T * ((projMatrix Aint * opBinEnt (f.dm W₁)).trace).re -
            μL * ((W₁ ∩ A).card : ℝ)) =
        (∑ W₁, f.heavyLaw W₁ * elecEnergy U μ W₁ (projMatrix Aint * f.dm W₁ * projMatrix Aint)) -
        T * (∑ W₁, f.heavyLaw W₁ * ((projMatrix Aint * opBinEnt (f.dm W₁)).trace).re) -
        μL * (∑ W₁, f.heavyLaw W₁ * ((W₁ ∩ A).card : ℝ)) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun W₁ _ => by ring
      · refine Finset.sum_congr rfl fun W₁ _ => by ring
    have hExp3 : ∑ W₂, Φt.heavyLaw W₂ *
          (elecEnergy U μ W₂ (projMatrix Ac * Φt.dm W₂ * projMatrix Ac) -
            T * ((projMatrix Ac * opBinEnt (Φt.dm W₂)).trace).re -
            μL * ((W₂ ∩ Ac).card : ℝ)) =
        (∑ W₂, Φt.heavyLaw W₂ * elecEnergy U μ W₂ (projMatrix Ac * Φt.dm W₂ * projMatrix Ac)) -
        T * (∑ W₂, Φt.heavyLaw W₂ * ((projMatrix Ac * opBinEnt (Φt.dm W₂)).trace).re) -
        μL * (∑ W₂, Φt.heavyLaw W₂ * ((W₂ ∩ Ac).card : ℝ)) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun W₂ _ => by ring
      · refine Finset.sum_congr rfl fun W₂ _ => by ring
    rw [hExp1, hExp2, hExp3, hElecSum, hCardSum, hShan]
    nlinarith
  -- Now average the Φt terms over t : Torus d L
  have hAvg_elec : (∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
        elecEnergy U μ W₂ (projMatrix Ac * (translateState Φ t).dm W₂ * projMatrix Ac)) / N ≤
      ((Ac.card : ℝ) / N) * (∑ W₀, Φ.heavyLaw W₀ * elecEnergy U μ W₀ (Φ.dm W₀)) +
      (bdryCard A : ℝ) * elecDensityFinite Φ := by
    -- Pointwise hopping error bound for any Γ' with Γ'.PosSemidef
    have hHop_le : ∀ (Γ' : Matrix (Torus d L) (Torus d L) ℂ), Γ'.PosSemidef →
        (hoppingMatrix d L * (projMatrix Ac * Γ' * projMatrix Ac)).trace.re ≤
          (1 / 2 : ℝ) * ∑ x : Torus d L, ∑ y : Torus d L,
            ((if x ∈ Ac then (1 : ℝ) else 0) + (if y ∈ Ac then (1 : ℝ) else 0)) *
              (hoppingMatrix d L x y * Γ' y x).re +
          (1 / 2 : ℝ) * ∑ x ∈ Ac, ∑ y ∈ A,
            if torusAdj x y then ((Γ' x x).re + (Γ' y y).re) else 0 := by
      intro Γ' hΓ'
      have hL : (hoppingMatrix d L * (projMatrix Ac * Γ' * projMatrix Ac)).trace.re =
          ∑ x : Torus d L, ∑ y : Torus d L,
            if x ∈ Ac ∧ y ∈ Ac then (hoppingMatrix d L x y * Γ' y x).re else 0 := by
        rw [Matrix.trace, Complex.re_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [projMatrix_mul_matrix_mul_projMatrix_apply]
        by_cases hx : x ∈ Ac <;> by_cases hy : y ∈ Ac <;> simp [hx, hy]
      rw [hL]
      have hDiff : (∑ x : Torus d L, ∑ y : Torus d L,
            if x ∈ Ac ∧ y ∈ Ac then (hoppingMatrix d L x y * Γ' y x).re else 0) -
          (1 / 2 : ℝ) * ∑ x : Torus d L, ∑ y : Torus d L,
            ((if x ∈ Ac then (1 : ℝ) else 0) + (if y ∈ Ac then (1 : ℝ) else 0)) *
              (hoppingMatrix d L x y * Γ' y x).re =
          (1 / 2 : ℝ) * (∑ x ∈ Ac, ∑ y ∈ A, if torusAdj x y then (Γ' y x).re else 0) +
          (1 / 2 : ℝ) * (∑ x ∈ A, ∑ y ∈ Ac, if torusAdj x y then (Γ' y x).re else 0) := by
        have hstep : ∀ x y : Torus d L,
            (if x ∈ Ac ∧ y ∈ Ac then (hoppingMatrix d L x y * Γ' y x).re else 0) -
            (1 / 2 : ℝ) * (((if x ∈ Ac then (1 : ℝ) else 0) + (if y ∈ Ac then (1 : ℝ) else 0)) *
              (hoppingMatrix d L x y * Γ' y x).re) =
            (1 / 2 : ℝ) * (if x ∈ Ac ∧ y ∈ A ∧ torusAdj x y then (Γ' y x).re else 0) +
            (1 / 2 : ℝ) * (if x ∈ A ∧ y ∈ Ac ∧ torusAdj x y then (Γ' y x).re else 0) := by
          intro x y
          by_cases hadj : torusAdj x y
          · have hh : (hoppingMatrix d L x y * Γ' y x).re = -(Γ' y x).re := by
              simp [hoppingMatrix, hadj, Complex.neg_re]
            rw [hh]
            have hAx : x ∈ Ac ↔ x ∉ A := by simp [Ac]
            have hAy : y ∈ Ac ↔ y ∉ A := by simp [Ac]
            by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
              simp [hAx, hAy, hx, hy, hadj] <;> ring
          · have hh : (hoppingMatrix d L x y * Γ' y x).re = 0 := by
              simp [hoppingMatrix, hadj]
            rw [hh]
            simp [hadj]
        calc (∑ x, ∑ y, if x ∈ Ac ∧ y ∈ Ac then (hoppingMatrix d L x y * Γ' y x).re else 0) -
              (1 / 2 : ℝ) * ∑ x, ∑ y, ((if x ∈ Ac then (1 : ℝ) else 0) + (if y ∈ Ac then (1 : ℝ) else 0)) *
                (hoppingMatrix d L x y * Γ' y x).re
            = ∑ x, ∑ y, ((if x ∈ Ac ∧ y ∈ Ac then (hoppingMatrix d L x y * Γ' y x).re else 0) -
                (1 / 2 : ℝ) * (((if x ∈ Ac then (1 : ℝ) else 0) + (if y ∈ Ac then (1 : ℝ) else 0)) *
                  (hoppingMatrix d L x y * Γ' y x).re)) := by
              rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          _ = ∑ x, ∑ y, ((1 / 2 : ℝ) * (if x ∈ Ac ∧ y ∈ A ∧ torusAdj x y then (Γ' y x).re else 0) +
                (1 / 2 : ℝ) * (if x ∈ A ∧ y ∈ Ac ∧ torusAdj x y then (Γ' y x).re else 0)) :=
              Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hstep x y
          _ = _ := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
              congr 1
              · congr 1
                rw [← Finset.sum_subset (Finset.subset_univ Ac)]
                · refine Finset.sum_congr rfl fun x hx => ?_
                  rw [← Finset.sum_subset (Finset.subset_univ A)]
                  · refine Finset.sum_congr rfl fun y hy => by simp [hx, hy]
                  · intro y _ hy; simp [hy]
                · intro x _ hx; simp [hx]
              · congr 1
                rw [← Finset.sum_subset (Finset.subset_univ A)]
                · refine Finset.sum_congr rfl fun x hx => ?_
                  rw [← Finset.sum_subset (Finset.subset_univ Ac)]
                  · refine Finset.sum_congr rfl fun y hy => by simp [hx, hy]
                  · intro y _ hy; simp [hy]
                · intro x _ hx; simp [hx]
      have hHerm : ∀ x y, (Γ' x y).re = (Γ' y x).re := fun x y => by
        have := congr_fun (congr_fun hΓ'.1 y) x
        simp only [Matrix.conjTranspose_apply, Complex.star_def] at this
        rw [← this, Complex.conj_re]
      have hSwap : (∑ x ∈ A, ∑ y ∈ Ac, if torusAdj x y then (Γ' y x).re else 0) =
          ∑ x ∈ Ac, ∑ y ∈ A, if torusAdj x y then (Γ' y x).re else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          by_cases h : torusAdj y x
          · simp [h, torusAdj_symm h, hHerm]
          · have h' : ¬ torusAdj x y := fun hxy => h (torusAdj_symm hxy)
            simp [h, h']
      have hBdry : ∑ x ∈ Ac, ∑ y ∈ A, (if torusAdj x y then (Γ' y x).re else 0) ≤
          (1 / 2 : ℝ) * ∑ x ∈ Ac, ∑ y ∈ A,
            if torusAdj x y then ((Γ' x x).re + (Γ' y y).re) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        split_ifs
        · have h2 := posSemidef_two_mul_re_le hΓ' y x one_pos
          simp only [one_mul, inv_one] at h2; linarith
        · simp
      linarith
    -- Apply hHop_le and average over t
    have hPerW : ∀ t W₂,
        elecEnergy U μ W₂ (projMatrix Ac * (translateState Φ t).dm W₂ * projMatrix Ac) ≤
          (1 / 2 : ℝ) * ∑ x : Torus d L, ∑ y : Torus d L,
            ((if x ∈ Ac then (1 : ℝ) else 0) + (if y ∈ Ac then (1 : ℝ) else 0)) *
              (hoppingMatrix d L x y * (translateState Φ t).dm W₂ y x).re -
          μ * (∑ x ∈ Ac, ((translateState Φ t).dm W₂ x x).re) +
          (match U with
           | .finite u => u * ∑ x ∈ W₂, if x ∈ Ac then ((translateState Φ t).dm W₂ x x).re else 0
           | .infinite => 0) +
          (1 / 2 : ℝ) * ∑ x ∈ Ac, ∑ y ∈ A,
            if torusAdj x y then
              (((translateState Φ t).dm W₂ x x).re + ((translateState Φ t).dm W₂ y y).re) else 0 := by
      intro t W₂
      let Γ' := (translateState Φ t).dm W₂
      have h0 := hHop_le Γ' ((translateState Φ t).dm_admissible W₂).1.1
      have hDiag : ((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) *
          (projMatrix Ac * Γ' * projMatrix Ac)).trace.re =
          (hoppingMatrix d L * (projMatrix Ac * Γ' * projMatrix Ac)).trace.re -
          μ * ∑ x ∈ Ac, (Γ' x x).re := by
        rw [sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.smul_mul, one_mul,
          Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, projMatrix_mul_projMatrix_trace, projMatrix_mul_trace_re]
      unfold elecEnergy
      rw [hDiag]
      cases U with
      | infinite => linarith
      | finite u =>
        have hrep : ∑ x ∈ W₂, ((projMatrix Ac * Γ' * projMatrix Ac) x x).re =
            ∑ x ∈ W₂, if x ∈ Ac then (Γ' x x).re else 0 := by
          refine Finset.sum_congr rfl fun x _ => by
            by_cases hx : x ∈ Ac <;> simp [projMatrix_mul_matrix_mul_projMatrix_apply, hx]
        rw [hrep]; linarith
    let uOfH (W : Finset (Torus d L)) (Γ : Matrix (Torus d L) (Torus d L) ℂ) : ℝ :=
      match U with | .finite u => u * ∑ x ∈ W, if x ∈ Ac then (Γ x x).re else 0 | .infinite => 0
    let uOfH0 (W : Finset (Torus d L)) (Γ : Matrix (Torus d L) (Torus d L) ℂ) : ℝ :=
      match U with | .finite u => u * ∑ x ∈ W, (Γ x x).re | .infinite => 0
    have hPerW : ∀ (t : Torus d L) (W₂ : Finset (Torus d L)),
        elecEnergy U μ W₂ (projMatrix Ac * (translateState Φ t).dm W₂ * projMatrix Ac) ≤
          (1 / 2 : ℝ) * ∑ x, ∑ y,
              ((if x ∈ Ac then (1 : ℝ) else 0) + (if y ∈ Ac then (1 : ℝ) else 0)) *
                (hoppingMatrix d L x y * (translateState Φ t).dm W₂ y x).re -
            μ * (∑ x ∈ Ac, ((translateState Φ t).dm W₂ x x).re) +
            uOfH W₂ ((translateState Φ t).dm W₂) +
            (1 / 2 : ℝ) * ∑ x ∈ Ac, ∑ y ∈ A,
              if torusAdj x y then
                (((translateState Φ t).dm W₂ x x).re + ((translateState Φ t).dm W₂ y y).re) else 0 := by
      intro t W₂
      have hhop := hHop_le ((translateState Φ t).dm W₂) ((translateState Φ t).dm_admissible W₂).1.1
      cases U with
      | infinite =>
        unfold elecEnergy; dsimp only [uOfH]
        rw [sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.smul_mul, one_mul,
          Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, projMatrix_mul_projMatrix_trace, projMatrix_mul_trace_re]
        linarith
      | finite u =>
        unfold elecEnergy; dsimp only [uOfH]
        rw [sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.smul_mul, one_mul,
          Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, projMatrix_mul_projMatrix_trace, projMatrix_mul_trace_re]
        have hUeq : ∑ x ∈ W₂, ((projMatrix Ac * (translateState Φ t).dm W₂ * projMatrix Ac) x x).re =
            ∑ x ∈ W₂, if x ∈ Ac then ((translateState Φ t).dm W₂ x x).re else 0 :=
          Finset.sum_congr rfl fun x _ => by
            rw [projMatrix_mul_matrix_mul_projMatrix_apply]
            by_cases hx : x ∈ Ac <;> simp [hx]
        rw [hUeq]; linarith
    have hSumLe : ∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
          elecEnergy U μ W₂ (projMatrix Ac * (translateState Φ t).dm W₂ * projMatrix Ac) ≤
        ∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
          ((1 / 2 : ℝ) * ∑ x, ∑ y,
              ((if x ∈ Ac then (1 : ℝ) else 0) + (if y ∈ Ac then (1 : ℝ) else 0)) *
                (hoppingMatrix d L x y * (translateState Φ t).dm W₂ y x).re -
            μ * (∑ x ∈ Ac, ((translateState Φ t).dm W₂ x x).re) +
            uOfH W₂ ((translateState Φ t).dm W₂) +
            (1 / 2 : ℝ) * ∑ x ∈ Ac, ∑ y ∈ A,
              if torusAdj x y then
                (((translateState Φ t).dm W₂ x x).re + ((translateState Φ t).dm W₂ y y).re) else 0) :=
      Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun W₂ _ =>
        mul_le_mul_of_nonneg_left (hPerW t W₂) ((translateState Φ t).heavyLaw_nonneg W₂)
    have hW0_dm : ∀ (W₀ : Finset (Torus d L)) (t : Torus d L),
        (translateState Φ t).dm (W₀.image (· + t)) = translateMatrix t (Φ.dm W₀) := fun W₀ t => by
      have h : (W₀.image (· + t)).image (· - t) = W₀ := by ext x; simp [sub_eq_add_neg]
      dsimp only [translateState]; rw [h]
    -- Evaluate each translated sum exactly via sum_translate_heavy + sum_translate_site
    have hAvg_hop : ∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
          ((1 / 2 : ℝ) * ∑ x, ∑ y,
            ((if x ∈ Ac then (1 : ℝ) else 0) + (if y ∈ Ac then (1 : ℝ) else 0)) *
              (hoppingMatrix d L x y * (translateState Φ t).dm W₂ y x).re) =
        (Ac.card : ℝ) * ∑ W₀, Φ.heavyLaw W₀ * (hoppingMatrix d L * Φ.dm W₀).trace.re := by
      rw [sum_translate_heavy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun W₀ _ => ?_
      rw [← mul_assoc, mul_comm (Ac.card : ℝ), mul_assoc]
      congr 1
      simp_rw [hW0_dm W₀]
      have hInner : ∀ t : Torus d L,
          (1 / 2 : ℝ) * ∑ x, ∑ y,
            ((if x ∈ Ac then (1 : ℝ) else 0) + (if y ∈ Ac then (1 : ℝ) else 0)) *
              (hoppingMatrix d L x y * translateMatrix t (Φ.dm W₀) y x).re =
          (1 / 2 : ℝ) * ∑ x, (if x ∈ Ac then (1 : ℝ) else 0) *
              ((hoppingMatrix d L * Φ.dm W₀) (x - t) (x - t)).re +
          (1 / 2 : ℝ) * ∑ y, (if y ∈ Ac then (1 : ℝ) else 0) *
              ((Φ.dm W₀ * hoppingMatrix d L) (y - t) (y - t)).re := by
        intro t
        simp only [add_mul, Finset.sum_add_distrib, mul_add]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [Matrix.mul_apply, Complex.re_sum, ← Equiv.sum_comp (Equiv.addRight t)]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hadj : torusAdj x (y + t) ↔ torusAdj (x - t) y := by
            simpa [add_sub_cancel_right] using (torusAdj_sub_iff x (y + t) t).symm
          simp only [Equiv.coe_addRight, translateMatrix, hoppingMatrix, add_sub_cancel_right, hadj]
        · congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [Matrix.mul_apply, Complex.re_sum, ← Equiv.sum_comp (Equiv.addRight t)]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hadj : torusAdj (x + t) y ↔ torusAdj x (y - t) := by
            simpa [add_sub_cancel_right] using (torusAdj_sub_iff (x + t) y t).symm
          simp only [Equiv.coe_addRight, translateMatrix, hoppingMatrix, add_sub_cancel_right, hadj]
          rw [mul_comm]
      simp_rw [hInner, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [sum_translate_site (fun x => if x ∈ Ac then (1 : ℝ) else 0) (fun u => ((hoppingMatrix d L * Φ.dm W₀) u u).re),
        sum_translate_site (fun y => if y ∈ Ac then (1 : ℝ) else 0) (fun u => ((Φ.dm W₀ * hoppingMatrix d L) u u).re)]
      have hAc_sum : (∑ x : Torus d L, if x ∈ Ac then (1 : ℝ) else 0) = (Ac.card : ℝ) := by
        simp [Finset.sum_ite]
      have htr1 : (∑ y : Torus d L, ((hoppingMatrix d L * Φ.dm W₀) y y).re) =
          (hoppingMatrix d L * Φ.dm W₀).trace.re := by
        simp [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      have htr2 : (∑ y : Torus d L, ((Φ.dm W₀ * hoppingMatrix d L) y y).re) =
          (hoppingMatrix d L * Φ.dm W₀).trace.re := by
        have := congr_arg Complex.re (Matrix.trace_mul_comm (Φ.dm W₀) (hoppingMatrix d L))
        simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using this
      rw [hAc_sum, htr1, htr2]; ring
    have hAvg_mu : ∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
          (μ * ∑ x ∈ Ac, ((translateState Φ t).dm W₂ x x).re) =
        (Ac.card : ℝ) * ∑ W₀, Φ.heavyLaw W₀ * (μ * (Φ.dm W₀).trace.re) := by
      rw [sum_translate_heavy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun W₀ _ => ?_
      rw [← mul_assoc, mul_comm (Ac.card : ℝ), mul_assoc]
      congr 1
      simp_rw [hW0_dm W₀, ← Finset.mul_sum]
      rw [mul_comm (Ac.card : ℝ), mul_assoc]
      congr 1
      have hSite : ∀ t, ∑ x ∈ Ac, (translateMatrix t (Φ.dm W₀) x x).re =
          ∑ x : Torus d L, (if x ∈ Ac then (1 : ℝ) else 0) * (Φ.dm W₀ (x - t) (x - t)).re := by
        intro t
        rw [← Finset.sum_subset (Finset.subset_univ Ac)]
        · refine Finset.sum_congr rfl fun x hx => by simp [hx, translateMatrix]
        · intro x _ hx; simp [hx]
      simp_rw [hSite]
      rw [sum_translate_site (fun x => if x ∈ Ac then (1 : ℝ) else 0) (fun u => (Φ.dm W₀ u u).re)]
      simp [Finset.sum_ite, Matrix.trace, Matrix.diag_apply, Complex.re_sum, mul_comm]
    have hAvg_U : ∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
          uOfH W₂ ((translateState Φ t).dm W₂) =
        (Ac.card : ℝ) * ∑ W₀, Φ.heavyLaw W₀ * uOfH0 W₀ (Φ.dm W₀) := by
      cases U with
      | infinite => simp [uOfH, uOfH0]
      | finite u =>
        dsimp only [uOfH, uOfH0]
        rw [sum_translate_heavy, Finset.mul_sum]
        refine Finset.sum_congr rfl fun W₀ _ => ?_
        rw [← mul_assoc, mul_comm (Ac.card : ℝ), mul_assoc]
        congr 1
        simp_rw [hW0_dm W₀, ← Finset.mul_sum]
        rw [mul_comm (Ac.card : ℝ), mul_assoc]
        congr 1
        have hSite : ∀ t, (∑ x ∈ W₀.image (· + t), if x ∈ Ac then (translateMatrix t (Φ.dm W₀) x x).re else 0) =
            ∑ x : Torus d L, (if x ∈ Ac then (1 : ℝ) else 0) *
              (if x - t ∈ W₀ then (Φ.dm W₀ (x - t) (x - t)).re else 0) := by
          intro t
          rw [← Finset.sum_subset (Finset.subset_univ (W₀.image (· + t)))]
          · refine Finset.sum_congr rfl fun x hx => ?_
            have hxm : x - t ∈ W₀ := by
              rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩; simpa using hy
            by_cases hxAc : x ∈ Ac <;> simp [hxAc, hxm, translateMatrix]
          · intro x _ hx
            have hxm : x - t ∉ W₀ := fun h => hx (Finset.mem_image.mpr ⟨x - t, h, sub_add_cancel x t⟩)
            simp [hxm]
        simp_rw [hSite]
        rw [sum_translate_site (fun x => if x ∈ Ac then (1 : ℝ) else 0) (fun u => if u ∈ W₀ then (Φ.dm W₀ u u).re else 0)]
        have h1 : (∑ x : Torus d L, if x ∈ Ac then (1 : ℝ) else 0) = (Ac.card : ℝ) := by simp [Finset.sum_ite]
        have h2 : (∑ y : Torus d L, if y ∈ W₀ then (Φ.dm W₀ y y).re else 0) =
            ∑ y ∈ W₀, (Φ.dm W₀ y y).re := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [h1, h2, mul_comm]
    have hAvg_bdry : ∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
          ((1 / 2 : ℝ) * ∑ x ∈ Ac, ∑ y ∈ A,
            if torusAdj x y then
              (((translateState Φ t).dm W₂ x x).re + ((translateState Φ t).dm W₂ y y).re) else 0) =
        (bdryCard A : ℝ) * (∑ W₀, Φ.heavyLaw W₀ * (Φ.dm W₀).trace.re) := by
      rw [sum_translate_heavy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun W₀ _ => ?_
      rw [← mul_assoc, mul_comm (bdryCard A : ℝ), mul_assoc]
      congr 1
      simp_rw [hW0_dm W₀, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hPair : ∀ x ∈ Ac, ∑ t : Torus d L, ∑ y ∈ A,
            (if torusAdj x y then
              ((translateMatrix t (Φ.dm W₀) x x).re + (translateMatrix t (Φ.dm W₀) y y).re) else 0) =
          ∑ y ∈ A, if torusAdj x y then (2 * (Φ.dm W₀).trace.re) else 0 := by
        intro x _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hadj : torusAdj x y
        · simp only [hadj, ↓reduceIte, Finset.sum_add_distrib, translateMatrix]
          have h1 : ∑ t : Torus d L, (Φ.dm W₀ (x - t) (x - t)).re = (Φ.dm W₀).trace.re :=
            (Equiv.sum_comp (Equiv.subLeft x) (fun z => (Φ.dm W₀ z z).re)).trans
              (by simp [Matrix.trace, Matrix.diag_apply, Complex.re_sum])
          have h2 : ∑ t : Torus d L, (Φ.dm W₀ (y - t) (y - t)).re = (Φ.dm W₀).trace.re :=
            (Equiv.sum_comp (Equiv.subLeft y) (fun z => (Φ.dm W₀ z z).re)).trans
              (by simp [Matrix.trace, Matrix.diag_apply, Complex.re_sum])
          linarith
        · simp [hadj]
      have hEq : ∑ x ∈ Ac, ∑ t : Torus d L, ∑ y ∈ A,
            (if torusAdj x y then
              ((translateMatrix t (Φ.dm W₀) x x).re + (translateMatrix t (Φ.dm W₀) y y).re) else 0) =
          (bdryCard A : ℝ) * (2 * (Φ.dm W₀).trace.re) := by
        calc _ = ∑ x ∈ Ac, ∑ y ∈ A, if torusAdj x y then (2 * (Φ.dm W₀).trace.re) else 0 :=
              Finset.sum_congr rfl fun x hx => hPair x hx
          _ = (((Ac ×ˢ A).filter fun p : Torus d L × Torus d L => torusAdj p.1 p.2).card : ℝ) *
              (2 * (Φ.dm W₀).trace.re) := by
              rw [← Finset.sum_product', Finset.sum_ite, Finset.sum_const_zero, add_zero,
                Finset.sum_const, nsmul_eq_mul]
          _ = (bdryCard A : ℝ) * (2 * (Φ.dm W₀).trace.re) := by
              congr 2
              unfold bdryCard
              congr 1
              ext p
              simp [Ac, and_assoc]
      rw [hEq]; ring
    -- Combine hSumLe with the 4 exact averages
    have hRhs : ∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
          ((1 / 2 : ℝ) * ∑ x, ∑ y,
              ((if x ∈ Ac then (1 : ℝ) else 0) + (if y ∈ Ac then (1 : ℝ) else 0)) *
                (hoppingMatrix d L x y * (translateState Φ t).dm W₂ y x).re -
            μ * (∑ x ∈ Ac, ((translateState Φ t).dm W₂ x x).re) +
            uOfH W₂ ((translateState Φ t).dm W₂) +
            (1 / 2 : ℝ) * ∑ x ∈ Ac, ∑ y ∈ A,
              if torusAdj x y then
                (((translateState Φ t).dm W₂ x x).re + ((translateState Φ t).dm W₂ y y).re) else 0) =
        (Ac.card : ℝ) * (∑ W₀, Φ.heavyLaw W₀ * elecEnergy U μ W₀ (Φ.dm W₀)) +
        (bdryCard A : ℝ) * (∑ W₀, Φ.heavyLaw W₀ * (Φ.dm W₀).trace.re) := by
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hAvg_hop, hAvg_mu, hAvg_U, hAvg_bdry]
      congr 1
      have hElec0 : ∀ W₀, elecEnergy U μ W₀ (Φ.dm W₀) =
          (hoppingMatrix d L * Φ.dm W₀).trace.re - μ * (Φ.dm W₀).trace.re + uOfH0 W₀ (Φ.dm W₀) := by
        intro W₀
        unfold elecEnergy
        rw [sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.smul_mul, one_mul,
          Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        cases U <;> rfl
      simp_rw [hElec0, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    have hdiv := div_le_div_of_nonneg_right (hSumLe.trans_eq hRhs) hN.le
    unfold elecDensityFinite
    dsimp only [N] at hdiv ⊢
    rw [add_div, mul_div_right_comm, mul_div_assoc] at hdiv
    exact hdiv
  have hAvg_opEnt : (∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
        ((projMatrix Ac * opBinEnt ((translateState Φ t).dm W₂)).trace).re) / N =
      ((Ac.card : ℝ) / N) * (∑ W₀, Φ.heavyLaw W₀ * trBinEnt (Φ.dm W₀)) := by
    rw [sum_translate_heavy]
    have hInner : ∀ W₀ : Finset (Torus d L), ∑ t : Torus d L,
          ((projMatrix Ac * opBinEnt ((translateState Φ t).dm (W₀.image (· + t)))).trace).re =
        (Ac.card : ℝ) * trBinEnt (Φ.dm W₀) := by
      intro W₀
      have hW0 : ∀ t : Torus d L, (translateState Φ t).dm (W₀.image (· + t)) =
          translateMatrix t (Φ.dm W₀) := fun t => by
        have h : (W₀.image (· + t)).image (· - t) = W₀ := by ext x; simp [sub_eq_add_neg]
        dsimp only [translateState]; rw [h]
      simp_rw [hW0, opBinEnt_translateMatrix, projMatrix_mul_trace_re]
      have hSite : ∀ t, ∑ x ∈ Ac, (translateMatrix t (opBinEnt (Φ.dm W₀)) x x).re =
          ∑ x : Torus d L, (if x ∈ Ac then (1 : ℝ) else 0) * (opBinEnt (Φ.dm W₀) (x - t) (x - t)).re := by
        intro t
        rw [← Finset.sum_subset (Finset.subset_univ Ac)]
        · refine Finset.sum_congr rfl fun x hx => by simp [hx, translateMatrix]
        · intro x _ hx; simp [hx]
      simp_rw [hSite]
      rw [sum_translate_site (fun x => if x ∈ Ac then (1 : ℝ) else 0) (fun u => (opBinEnt (Φ.dm W₀) u u).re)]
      simp [Finset.sum_ite, trBinEnt, Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    simp_rw [hInner]
    have : ∑ W₀, Φ.heavyLaw W₀ * ((Ac.card : ℝ) * trBinEnt (Φ.dm W₀)) =
        (Ac.card : ℝ) * ∑ W₀, Φ.heavyLaw W₀ * trBinEnt (Φ.dm W₀) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun W₀ _ => by ring
    rw [this, mul_div_right_comm]
  have hAvg_card : (∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
        ((W₂ ∩ Ac).card : ℝ)) / N =
      ((Ac.card : ℝ) / N) * (∑ W₀, Φ.heavyLaw W₀ * (W₀.card : ℝ)) := by
    rw [sum_translate_heavy]
    have hInner : ∀ W₀ : Finset (Torus d L), ∑ t : Torus d L, (((W₀.image (· + t)) ∩ Ac).card : ℝ) =
        (Ac.card : ℝ) * (W₀.card : ℝ) := by
      intro W₀
      have hSite : ∀ t, (((W₀.image (· + t)) ∩ Ac).card : ℝ) =
          ∑ x : Torus d L, (if x ∈ Ac then (1 : ℝ) else 0) * (if x - t ∈ W₀ then (1 : ℝ) else 0) := by
        intro t
        have : ∑ x : Torus d L, (if x ∈ Ac then (1 : ℝ) else 0) * (if x - t ∈ W₀ then (1 : ℝ) else 0) =
            ∑ x : Torus d L, if x ∈ (W₀.image (· + t)) ∩ Ac then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hiff : x ∈ W₀.image (· + t) ↔ x - t ∈ W₀ := by
            constructor
            · rintro h; rcases Finset.mem_image.mp h with ⟨y, hy, rfl⟩; simpa using hy
            · intro h; exact Finset.mem_image.mpr ⟨x - t, h, sub_add_cancel x t⟩
          by_cases h1 : x ∈ Ac <;> by_cases h2 : x - t ∈ W₀ <;>
            simp only [Finset.mem_inter, h1, h2, hiff, and_self, and_false, and_true,
              ↓reduceIte, mul_one, mul_zero, zero_mul]
        rw [this, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp_rw [hSite]
      rw [sum_translate_site (fun x => if x ∈ Ac then (1 : ℝ) else 0) (fun u => if u ∈ W₀ then (1 : ℝ) else 0)]
      simp [Finset.sum_ite]
    simp_rw [hInner]
    have : ∑ W₀, Φ.heavyLaw W₀ * ((Ac.card : ℝ) * (W₀.card : ℝ)) =
        (Ac.card : ℝ) * ∑ W₀, Φ.heavyLaw W₀ * (W₀.card : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun W₀ _ => by ring
    rw [this, mul_div_right_comm]
  have hAvg_shan := shearer_translateState Φ Ac
  -- Combine all averages
  have hSum_t := Finset.sum_le_sum (s := Finset.univ) fun t _ => hper_t t
  have hDiv_t := div_le_div_of_nonneg_right hSum_t hN.le
  have hConst : (∑ _t : Torus d L, localFh d L U T μ μL A f) / N = localFh d L U T μ μL A f := by
    rw [Finset.sum_const, card_univ_torus, nsmul_eq_mul, mul_div_cancel_left₀ _ hN.ne']
  have hSplit_clean : (∑ t : Torus d L, (localFh d L U T μ μL A f +
        (∑ W₂, (translateState Φ t).heavyLaw W₂ *
          (elecEnergy U μ W₂ (projMatrix Ac * (translateState Φ t).dm W₂ * projMatrix Ac) -
            T * ((projMatrix Ac * opBinEnt ((translateState Φ t).dm W₂)).trace).re -
            μL * ((W₂ ∩ Ac).card : ℝ))) -
        T * shannonEnt (marginalLaw (translateState Φ t).heavyLaw Ac))) / N =
      localFh d L U T μ μL A f +
      (∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
        elecEnergy U μ W₂ (projMatrix Ac * (translateState Φ t).dm W₂ * projMatrix Ac)) / N -
      T * ((∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
        ((projMatrix Ac * opBinEnt ((translateState Φ t).dm W₂)).trace).re) / N) -
      μL * ((∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
        ((W₂ ∩ Ac).card : ℝ)) / N) -
      T * ((∑ t : Torus d L, shannonEnt (marginalLaw (translateState Φ t).heavyLaw Ac)) / N) := by
    have hIn : ∀ t, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
          (elecEnergy U μ W₂ (projMatrix Ac * (translateState Φ t).dm W₂ * projMatrix Ac) -
            T * ((projMatrix Ac * opBinEnt ((translateState Φ t).dm W₂)).trace).re -
            μL * ((W₂ ∩ Ac).card : ℝ)) =
        (∑ W₂, (translateState Φ t).heavyLaw W₂ *
          elecEnergy U μ W₂ (projMatrix Ac * (translateState Φ t).dm W₂ * projMatrix Ac)) -
        T * (∑ W₂, (translateState Φ t).heavyLaw W₂ *
          ((projMatrix Ac * opBinEnt ((translateState Φ t).dm W₂)).trace).re) -
        μL * (∑ W₂, (translateState Φ t).heavyLaw W₂ * ((W₂ ∩ Ac).card : ℝ)) := by
      intro t
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun W₂ _ => by ring
      · refine Finset.sum_congr rfl fun W₂ _ => by ring
    simp_rw [hIn]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sub_div, add_div,
      hConst, mul_div_assoc]
    ring
  have hFreePhi : freeEnergyFunc d L U T μ μL Φ =
      (∑ W₀, Φ.heavyLaw W₀ * elecEnergy U μ W₀ (Φ.dm W₀)) -
      T * (∑ W₀, Φ.heavyLaw W₀ * trBinEnt (Φ.dm W₀)) -
      μL * (∑ W₀, Φ.heavyLaw W₀ * (W₀.card : ℝ)) -
      T * shannonEnt Φ.heavyLaw := by
    simp only [freeEnergyFunc, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; congr 1; congr 1
    · refine Finset.sum_congr rfl fun W₀ _ => by ring
    · refine Finset.sum_congr rfl fun W₀ _ => by ring
  rw [hSplit_clean, hAvg_opEnt, hAvg_card] at hDiv_t
  have hPhi_mul : ((Ac.card : ℝ) / N) * freeEnergyFunc d L U T μ μL Φ =
      ((Ac.card : ℝ) / N) * (∑ W₀, Φ.heavyLaw W₀ * elecEnergy U μ W₀ (Φ.dm W₀)) -
      T * (((Ac.card : ℝ) / N) * (∑ W₀, Φ.heavyLaw W₀ * trBinEnt (Φ.dm W₀))) -
      μL * (((Ac.card : ℝ) / N) * (∑ W₀, Φ.heavyLaw W₀ * (W₀.card : ℝ))) -
      T * (((Ac.card : ℝ) / N) * shannonEnt Φ.heavyLaw) := by
    rw [hFreePhi]; ring
  have hAvg_shan' : ((Ac.card : ℝ) / N) * shannonEnt Φ.heavyLaw ≤
      (∑ t : Torus d L, shannonEnt (marginalLaw (translateState Φ t).heavyLaw Ac)) / N := hAvg_shan
  have hT_shan : -T * ((∑ t : Torus d L, shannonEnt (marginalLaw (translateState Φ t).heavyLaw Ac)) / N) ≤
      -T * (((Ac.card : ℝ) / N) * shannonEnt Φ.heavyLaw) := by
    have := mul_le_mul_of_nonneg_left hAvg_shan' hT.le; linarith
  rw [hPhi_mul]
  linarith [hDiv_t, hAvg_elec, hT_shan]

/-- **Proposition 4.2 (Regions with many heavy particles).** Given `MatrixEntropyInput d`,
    `d ≥ 2`, compact `K ⊆ (-2d, 2d)`, under the Section 4 parameter hypotheses and coexistence
    `μ_L`, every union of cubes `O` and state `f` satisfy the random-shift heavy-rich lower
    bound with boundary price `C b s^{d-1} n_O`. -/
theorem proposition_4_2 (d : ℕ) (hd : 2 ≤ d) (K : Set ℝ) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ)))
    (hEnt : MatrixEntropyInput d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ μ ∈ K, ∀ (U : Repulsion), U.ge C →
        ∀ (b η T : ℝ) (s : ℕ),
          0 < b → b ≤ 1 / 16 → 1 ≤ s →
          0 < η → η ≤ b / (4 * (s : ℝ)) → (s : ℝ) * η ≤ b → 0 < T → T ≤ η / 8 →
          ∃ L₀ : ℕ, 3 * s ≤ L₀ ∧
            ∀ (L : ℕ) [NeZero L] [NeZero (L / s)], L₀ ≤ L → s ∣ L →
              ∀ (μL : ℝ),
                |μL - freePressureZero d μ| ≤ η →
                phiE d L U T μ μL b s = phiH d L U T μ μL b s →
                ∀ (Ocubes : Finset (Torus d (L / s))) (f : State d L U),
                  let O := unionCubes L s Ocubes
                  let QO := boundaryCubes Ocubes
                  let nO : ℝ := (QO.card : ℝ)
                  let shifts := shiftVectors d L s
                  let avgFh : ℝ :=
                    (∑ τ ∈ shifts, localFh d L U T μ μL (O.image (· + τ)) f) / (shifts.card : ℝ)
                  let avgOm : ℝ :=
                    (∑ τ ∈ shifts, ∑ W : Finset (Torus d L),
                      f.heavyLaw W * (((O.image (· + τ)) \ W).card : ℝ)) / (shifts.card : ℝ)
                  let avgVol : ℝ :=
                    (∑ τ ∈ shifts, ((O.image (· + τ)).card : ℝ)) / (shifts.card : ℝ)
                  phiH d L U T μ μL b s * avgVol - C * b * ((s ^ (d - 1) : ℕ) : ℝ) * nO ≤
                    avgFh + ((1 : ℝ) / (s : ℝ)) * max 0 (avgOm - 3 * b * avgVol) := by
  obtain ⟨c_star, U_min, _, hUmin6, hCoex⟩ := coexistence_minimizers d hd K hK_comp hK_sub
  let C : ℝ := max U_min (20 * (d : ℝ))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : (0 : ℝ) < 20 * (d : ℝ)) (le_max_right _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro μ hμ U hU b η T s hb hb16 hs hη hηb _ hT hTη
  have hU_min : U.ge U_min := by
    cases U with
    | finite u => exact le_trans (le_max_left _ _) hU
    | infinite => trivial
  obtain ⟨L₀, h3sL0, hCoexL⟩ := hCoex μ hμ U hU_min b η T s hb hb16 hs hη hηb hT hTη
  refine ⟨L₀, h3sL0, ?_⟩
  intro L _ _ hL hdiv μL hμL hEqPhi Ocubes f O QO nO shifts avgFh avgOm avgVol
  have hL3 : 3 ≤ L := by omega
  have h3s : 3 * s ≤ L := le_trans h3sL0 hL
  have hN : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := torus_card_pos d L
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hSh_card : shifts.card = s ^ d := shiftVectors_card (by omega)
  have hSh_pos : (0 : ℝ) < (shifts.card : ℝ) := by
    rw [hSh_card]; exact_mod_cast pow_pos (by omega : 0 < s) d
  by_cases hUniv : Ocubes = Finset.univ
  · -- Case Ocubes = univ
    have hO_univ : O = Finset.univ := by simp only [O, hUniv]; exact unionCubes_univ hs hdiv
    have hImg_univ : ∀ τ : Torus d L, O.image (· + τ) = Finset.univ := fun τ => by
      rw [hO_univ]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨x - τ, sub_add_cancel x τ⟩
    have hLocal : ∀ τ : Torus d L,
        localFh d L U T μ μL (O.image (· + τ)) f = freeEnergyFunc d L U T μ μL f := by
      intro τ
      rw [hImg_univ τ]
      simp only [localFh, ↓reduceIte, projMatrix_univ, one_mul, mul_one, Finset.inter_univ,
        marginalLaw_univ, freeEnergyFunc, trBinEnt]
    have hAvgFh : avgFh = freeEnergyFunc d L U T μ μL f := by
      simp only [avgFh, hLocal, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hSh_pos.ne']
    have hAvgVol : avgVol = ((L ^ d : ℕ) : ℝ) := by
      simp only [avgVol, hImg_univ, card_univ_torus, Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hSh_pos.ne']
    have hAvgOm : avgOm = ((L ^ d : ℕ) : ℝ) * (1 - heavyDensityFinite f) := by
      have hcard : ∀ W : Finset (Torus d L), ((Finset.univ \ W).card : ℝ) =
          ((L ^ d : ℕ) : ℝ) - (W.card : ℝ) := fun W => by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ W), card_univ_torus,
          Nat.cast_sub (Finset.card_le_univ W |>.trans_eq (card_univ_torus d L))]
      simp only [avgOm, hImg_univ, hcard, Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hSh_pos.ne', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        f.heavyLaw_sum, one_mul, heavyDensityFinite]
      field_simp [hN.ne']
    have hRest : avgFh + ((1 : ℝ) / (s : ℝ)) * max 0 (avgOm - 3 * b * avgVol) =
        restrictedFh d L U T μ μL b s f := by
      rw [hAvgFh, hAvgOm, hAvgVol]
      unfold restrictedFh
      have hfact : ((L ^ d : ℕ) : ℝ) * (1 - heavyDensityFinite f) - 3 * b * ((L ^ d : ℕ) : ℝ) =
          ((L ^ d : ℕ) : ℝ) * (1 - 3 * b - heavyDensityFinite f) := by ring
      rw [hfact]
      have hmax : max 0 (((L ^ d : ℕ) : ℝ) * (1 - 3 * b - heavyDensityFinite f)) =
          ((L ^ d : ℕ) : ℝ) * max 0 (1 - 3 * b - heavyDensityFinite f) := by
        rw [mul_max_of_nonneg _ _ hN.le, mul_zero]
      rw [hmax]; ring
    rw [hRest, hAvgVol]
    have hle := phiH_le_restrictedFh hL3 U T hT μ μL b s f
    have hnn : 0 ≤ C * b * ((s ^ (d - 1) : ℕ) : ℝ) * nO := by positivity
    linarith
  · -- Case Ocubes ≠ univ
    have hO_ne : O ≠ Finset.univ := fun h => hUniv ((unionCubes_eq_univ_iff hs hdiv Ocubes).mp h)
    have hImg_ne : ∀ τ : Torus d L, O.image (· + τ) ≠ Finset.univ := fun τ h => by
      apply hO_ne
      ext x
      simp only [Finset.mem_univ, iff_true]
      have hx : x + τ ∈ O.image (· + τ) := by rw [h]; exact Finset.mem_univ _
      rcases Finset.mem_image.mp hx with ⟨y, hy, hy_eq⟩
      exact add_right_cancel hy_eq ▸ hy
    obtain ⟨_, _, _, ⟨Φh, hΦh_min, _, hΦh_elec⟩⟩ := hCoexL L hL μL hμL hEqPhi
    -- Uniform mixture Ξ over (τ, t) ∈ shifts × Torus d L
    let ι := {τ : Torus d L // τ ∈ shifts} × Torus d L
    let p : ι → ℝ := fun _ => 1 / ((shifts.card : ℝ) * ((L ^ d : ℕ) : ℝ))
    have hp0 : ∀ i : ι, 0 ≤ p i := fun _ => by positivity
    have hp1 : ∑ i : ι, p i = 1 := by
      simp only [p, ι, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
        nsmul_eq_mul]
      rw [card_torus, Nat.cast_mul]
      field_simp [hSh_pos.ne', hN.ne']
    let S : ι → State d L U := fun i => gluedStateH (O.image (· + i.1.1)) (hImg_ne i.1.1) f Φh i.2
    let Ξ : State d L U := mixState p hp0 hp1 S
    have hPhiH_le : phiH d L U T μ μL b s * ((L ^ d : ℕ) : ℝ) ≤
        restrictedFh d L U T μ μL b s Ξ :=
      phiH_le_restrictedFh hL3 U T hT μ μL b s Ξ
    have hMix_le : freeEnergyFunc d L U T μ μL Ξ ≤
        ∑ i : ι, p i * freeEnergyFunc d L U T μ μL (S i) :=
      freeEnergyFunc_mixState_le hL3 hEnt hT μ μL p hp0 hp1 S
    have hAvg_fe : ∑ i : ι, p i * freeEnergyFunc d L U T μ μL (S i) ≤
        avgFh + ((((L ^ d : ℕ) : ℝ) - avgVol) / ((L ^ d : ℕ) : ℝ)) *
          freeEnergyFunc d L U T μ μL Φh +
        (bdryCard O : ℝ) * elecDensityFinite Φh := by
      have hrewrite : ∑ i : ι, p i * freeEnergyFunc d L U T μ μL (S i) =
          (∑ τ ∈ shifts, (∑ t : Torus d L,
            freeEnergyFunc d L U T μ μL (gluedStateH (O.image (· + τ)) (hImg_ne τ) f Φh t)) /
              ((L ^ d : ℕ) : ℝ)) / (shifts.card : ℝ) := by
        rw [Fintype.sum_prod_type]
        simp only [p, S]
        rw [Finset.sum_coe_sort shifts (fun τ => ∑ t : Torus d L,
          1 / ((shifts.card : ℝ) * ((L ^ d : ℕ) : ℝ)) *
            freeEnergyFunc d L U T μ μL (gluedStateH (O.image (· + τ)) (hImg_ne τ) f Φh t))]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [← Finset.mul_sum]; ring
      rw [hrewrite]
      have hPerTau : ∀ τ ∈ shifts,
          (∑ t : Torus d L,
            freeEnergyFunc d L U T μ μL (gluedStateH (O.image (· + τ)) (hImg_ne τ) f Φh t)) /
              ((L ^ d : ℕ) : ℝ) ≤
          localFh d L U T μ μL (O.image (· + τ)) f +
          ((((L ^ d : ℕ) : ℝ) - ((O.image (· + τ)).card : ℝ)) / ((L ^ d : ℕ) : ℝ)) *
            freeEnergyFunc d L U T μ μL Φh +
          (bdryCard O : ℝ) * elecDensityFinite Φh := by
        intro τ _
        have h := freeEnergyFunc_gluedStateH_avg_t_le hL3 hEnt hT μ μL
          (O.image (· + τ)) (hImg_ne τ) f Φh
        dsimp only at h
        have hcard : ((Finset.univ \ O.image (· + τ)).card : ℝ) =
            ((L ^ d : ℕ) : ℝ) - ((O.image (· + τ)).card : ℝ) := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), card_univ_torus,
            Nat.cast_sub (Finset.card_le_univ _ |>.trans_eq (card_univ_torus d L))]
        rwa [hcard, bdryCard_translate] at h
      have hsum := div_le_div_of_nonneg_right (Finset.sum_le_sum hPerTau) hSh_pos.le
      refine le_trans hsum (le_of_eq ?_)
      simp only [Finset.sum_add_distrib, add_div, avgFh, avgVol]
      congr 1
      · congr 1
        simp only [sub_div, sub_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.sum_mul, ← Finset.sum_div]
        field_simp [hSh_pos.ne', hN.ne']
      · rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hSh_pos.ne']
    -- Heavy density of Ξ: N * (1 - 3b - g(Ξ)) = (avgOm - 3b * avgVol) + ((N - avgVol)/N) * N * (1 - 3b - g(Φh))
    have hPen_split : ((L ^ d : ℕ) : ℝ) * (1 - 3 * b - heavyDensityFinite Ξ) =
        (avgOm - 3 * b * avgVol) +
        ((((L ^ d : ℕ) : ℝ) - avgVol) / ((L ^ d : ℕ) : ℝ)) *
          (((L ^ d : ℕ) : ℝ) * (1 - 3 * b - heavyDensityFinite Φh)) := by
      have hgΞ : heavyDensityFinite Ξ = ∑ i : ι, p i * heavyDensityFinite (S i) :=
        heavyDensityFinite_mixState p hp0 hp1 S
      have hgSi : ∀ τ (hτ : τ ∈ shifts),
          (∑ t : Torus d L, heavyDensityFinite (gluedStateH (O.image (· + τ)) (hImg_ne τ) f Φh t)) /
              ((L ^ d : ℕ) : ℝ) =
          (∑ W, f.heavyLaw W * ((W ∩ O.image (· + τ)).card : ℝ)) / ((L ^ d : ℕ) : ℝ) +
          ((((L ^ d : ℕ) : ℝ) - ((O.image (· + τ)).card : ℝ)) / ((L ^ d : ℕ) : ℝ)) *
            heavyDensityFinite Φh := by
        intro τ _
        let A := O.image (· + τ)
        let Ac := Finset.univ \ A
        have hdisj : Disjoint A Ac := Finset.disjoint_sdiff
        have huniv : A ∪ Ac = Finset.univ := by ext x; simp [Ac]
        have hPerT : ∀ t : Torus d L,
            heavyDensityFinite (gluedStateH A (hImg_ne τ) f Φh t) =
            ((∑ W₁, f.heavyLaw W₁ * ((W₁ ∩ A).card : ℝ)) +
             (∑ W₂, (translateState Φh t).heavyLaw W₂ * ((W₂ ∩ Ac).card : ℝ))) /
              ((L ^ d : ℕ) : ℝ) := by
          intro t
          let Φt := translateState Φh t
          let PA := marginalLaw f.heavyLaw A
          let PAc := marginalLaw Φt.heavyLaw Ac
          unfold heavyDensityFinite
          congr 1
          have hsplit : ∀ W : Finset (Torus d L), (W.card : ℝ) =
              ((W ∩ A).card : ℝ) + ((W ∩ Ac).card : ℝ) := fun W => by
            have hu : W = (W ∩ A) ∪ (W ∩ Ac) := by
              rw [← Finset.inter_union_distrib_left, huniv, Finset.inter_univ]
            have hd : Disjoint (W ∩ A) (W ∩ Ac) :=
              hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
            conv_lhs => rw [hu, Finset.card_union_of_disjoint hd]
            push_cast; rfl
          have hsplit_sum : ∑ W : Finset (Torus d L),
              (gluedStateH A (hImg_ne τ) f Φh t).heavyLaw W * (W.card : ℝ) =
              (∑ W, (gluedStateH A (hImg_ne τ) f Φh t).heavyLaw W * ((W ∩ A).card : ℝ)) +
              (∑ W, (gluedStateH A (hImg_ne τ) f Φh t).heavyLaw W * ((W ∩ Ac).card : ℝ)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun W _ => by rw [hsplit W, mul_add]
          rw [hsplit_sum]
          have hInter : ∀ S₁ ∈ A.powerset, ∀ S₂ ∈ Ac.powerset, (S₁ ∪ S₂) ∩ A = S₁ ∧ (S₁ ∪ S₂) ∩ Ac = S₂ := by
            intro S₁ hS₁ S₂ hS₂
            simp only [Finset.mem_powerset] at hS₁ hS₂
            exact ⟨by rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hS₁,
                Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_right hS₂).symm, Finset.union_empty],
              by rw [Finset.union_inter_distrib_right,
                Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hS₁),
                Finset.inter_eq_left.mpr hS₂, Finset.empty_union]⟩
          have hU1 : ∑ S₁ ∈ A.powerset, PA S₁ = 1 := by
            rw [← marginalLaw_sum f.heavyLaw f.heavyLaw_sum A]
            exact Finset.sum_subset (Finset.subset_univ _) fun S₁ _ hS₁ =>
              marginalLaw_eq_zero_of_not_subset _ _ _ (Finset.mem_powerset.not.mp hS₁)
          have hV1 : ∑ S₂ ∈ Ac.powerset, PAc S₂ = 1 := by
            rw [← marginalLaw_sum Φt.heavyLaw Φt.heavyLaw_sum Ac]
            exact Finset.sum_subset (Finset.subset_univ _) fun S₂ _ hS₂ =>
              marginalLaw_eq_zero_of_not_subset _ _ _ (Finset.mem_powerset.not.mp hS₂)
          congr 1
          · rw [sum_powerset_disjoint_union hdisj _ (fun W hW => by exfalso; exact hW (by rw [huniv]; exact Finset.subset_univ W))]
            calc _ = ∑ S₁ ∈ A.powerset, (∑ S₂ ∈ Ac.powerset, PAc S₂) * (PA S₁ * (S₁.card : ℝ)) := by
                  refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun S₂ hS₂ => by
                    simp only [gluedStateH, PA, PAc, Φt, Ac, (hInter S₁ hS₁ S₂ hS₂).1,
                      (hInter S₁ hS₁ S₂ hS₂).2]; ring
              _ = ∑ S₁ ∈ A.powerset, PA S₁ * (S₁.card : ℝ) := by simp [hV1]
              _ = _ := by
                  simp only [PA, marginalLaw, Finset.sum_mul]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun W₁ _ => by
                    simp only [ite_mul, zero_mul]
                    rw [Finset.sum_ite_eq, if_pos (Finset.mem_powerset.mpr Finset.inter_subset_right)]
          · rw [sum_powerset_disjoint_union hdisj _ (fun W hW => by exfalso; exact hW (by rw [huniv]; exact Finset.subset_univ W))]
            calc _ = (∑ S₁ ∈ A.powerset, PA S₁) * ∑ S₂ ∈ Ac.powerset, PAc S₂ * (S₂.card : ℝ) := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun S₂ hS₂ => by
                    simp only [gluedStateH, PA, PAc, Φt, Ac, (hInter S₁ hS₁ S₂ hS₂).1,
                      (hInter S₁ hS₁ S₂ hS₂).2]; ring
              _ = ∑ S₂ ∈ Ac.powerset, PAc S₂ * (S₂.card : ℝ) := by simp [hU1]
              _ = _ := by
                  simp only [PAc, marginalLaw, Finset.sum_mul]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun W₂ _ => by
                    simp only [ite_mul, zero_mul]
                    rw [Finset.sum_ite_eq, if_pos (Finset.mem_powerset.mpr Finset.inter_subset_right)]
        simp_rw [show O.image (· + τ) = A from rfl, hPerT, add_div, Finset.sum_add_distrib, add_div]
        congr 1
        · rw [Finset.sum_const, card_univ_torus, nsmul_eq_mul, mul_div_cancel_left₀ _ hN.ne']
        · rw [← Finset.sum_div, sum_translate_heavy]
          have hIn : ∀ W₀ : Finset (Torus d L), ∑ t : Torus d L, (((W₀.image (· + t)) ∩ Ac).card : ℝ) =
              (Ac.card : ℝ) * (W₀.card : ℝ) := fun W₀ => by
            have hSite : ∀ t, (((W₀.image (· + t)) ∩ Ac).card : ℝ) =
                ∑ x : Torus d L, (if x ∈ Ac then (1 : ℝ) else 0) * (if x - t ∈ W₀ then (1 : ℝ) else 0) := by
              intro t
              have : ∑ x : Torus d L, (if x ∈ Ac then (1 : ℝ) else 0) * (if x - t ∈ W₀ then (1 : ℝ) else 0) =
                  ∑ x : Torus d L, if x ∈ (W₀.image (· + t)) ∩ Ac then (1 : ℝ) else 0 := by
                refine Finset.sum_congr rfl fun x _ => ?_
                have hiff : x ∈ W₀.image (· + t) ↔ x - t ∈ W₀ := by
                  constructor
                  · intro h; rcases Finset.mem_image.mp h with ⟨y, hy, rfl⟩; simpa using hy
                  · intro h; exact Finset.mem_image.mpr ⟨x - t, h, sub_add_cancel x t⟩
                by_cases h1 : x ∈ Ac <;> by_cases h2 : x - t ∈ W₀ <;>
                  simp only [Finset.mem_inter, h1, h2, hiff, and_self, and_false, and_true,
                    ↓reduceIte, mul_one, mul_zero, zero_mul]
              rw [this, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                nsmul_eq_mul, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
            simp_rw [hSite]
            rw [sum_translate_site (fun x => if x ∈ Ac then (1 : ℝ) else 0) (fun u => if u ∈ W₀ then (1 : ℝ) else 0)]
            simp [Finset.sum_ite]
          simp_rw [hIn]
          have hAc_card : (Ac.card : ℝ) = ((L ^ d : ℕ) : ℝ) - (A.card : ℝ) := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), card_univ_torus,
              Nat.cast_sub (Finset.card_le_univ _ |>.trans_eq (card_univ_torus d L))]
          unfold heavyDensityFinite
          have : ∑ W₀, Φh.heavyLaw W₀ * ((Ac.card : ℝ) * (W₀.card : ℝ)) =
              (Ac.card : ℝ) * ∑ W₀, Φh.heavyLaw W₀ * (W₀.card : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun W₀ _ => by ring
          rw [this, hAc_card]; ring
      have hgΞ_eval : ((L ^ d : ℕ) : ℝ) * heavyDensityFinite Ξ =
          (avgVol - avgOm) + ((((L ^ d : ℕ) : ℝ) - avgVol) / ((L ^ d : ℕ) : ℝ)) *
            (((L ^ d : ℕ) : ℝ) * heavyDensityFinite Φh) := by
        rw [hgΞ, Fintype.sum_prod_type]
        simp only [p, S]
        rw [Finset.sum_coe_sort shifts (fun τ => ∑ t : Torus d L,
          1 / ((shifts.card : ℝ) * ((L ^ d : ℕ) : ℝ)) *
            heavyDensityFinite (gluedStateH (O.image (· + τ)) (hImg_ne τ) f Φh t))]
        have hstep : ∑ τ ∈ shifts, ∑ t : Torus d L,
            1 / ((shifts.card : ℝ) * ((L ^ d : ℕ) : ℝ)) *
              heavyDensityFinite (gluedStateH (O.image (· + τ)) (hImg_ne τ) f Φh t) =
            (∑ τ ∈ shifts, ((∑ W, f.heavyLaw W * ((W ∩ O.image (· + τ)).card : ℝ)) / ((L ^ d : ℕ) : ℝ) +
              ((((L ^ d : ℕ) : ℝ) - ((O.image (· + τ)).card : ℝ)) / ((L ^ d : ℕ) : ℝ)) *
                heavyDensityFinite Φh)) / (shifts.card : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun τ hτ => ?_
          rw [← Finset.mul_sum, ← hgSi τ hτ]; ring
        rw [hstep]
        have hOm_rel : ∀ τ : Torus d L,
            ∑ W, f.heavyLaw W * ((W ∩ O.image (· + τ)).card : ℝ) =
            ((O.image (· + τ)).card : ℝ) -
            ∑ W, f.heavyLaw W * (((O.image (· + τ)) \ W).card : ℝ) := by
          intro τ
          have hcard : ∀ W : Finset (Torus d L), ((W ∩ O.image (· + τ)).card : ℝ) =
              ((O.image (· + τ)).card : ℝ) - (((O.image (· + τ)) \ W).card : ℝ) := fun W => by
            have h1 := Finset.card_sdiff_add_card_inter (O.image (· + τ)) W
            rw [Finset.inter_comm] at h1
            have h1' : (((O.image (· + τ)) \ W).card : ℝ) + ((W ∩ O.image (· + τ)).card : ℝ) =
                ((O.image (· + τ)).card : ℝ) := by exact_mod_cast h1
            linarith
          simp_rw [hcard, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, f.heavyLaw_sum, one_mul]
        simp_rw [hOm_rel]
        simp only [avgVol, avgOm, Finset.sum_add_distrib, Finset.sum_sub_distrib, sub_div, add_div,
          sub_mul, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.sum_div]
        field_simp [hN.ne', hSh_pos.ne']
      have hsimp_rhs : ((((L ^ d : ℕ) : ℝ) - avgVol) / ((L ^ d : ℕ) : ℝ)) *
            (((L ^ d : ℕ) : ℝ) * (1 - 3 * b - heavyDensityFinite Φh)) =
          (((L ^ d : ℕ) : ℝ) - avgVol) * (1 - 3 * b) -
          ((((L ^ d : ℕ) : ℝ) - avgVol) / ((L ^ d : ℕ) : ℝ)) *
            (((L ^ d : ℕ) : ℝ) * heavyDensityFinite Φh) := by
        field_simp [hN.ne']
      rw [hsimp_rhs]; linarith
    have hPen_le : (((L ^ d : ℕ) : ℝ) / (s : ℝ)) * max 0 (1 - 3 * b - heavyDensityFinite Ξ) ≤
        ((1 : ℝ) / (s : ℝ)) * max 0 (avgOm - 3 * b * avgVol) +
        ((((L ^ d : ℕ) : ℝ) - avgVol) / ((L ^ d : ℕ) : ℝ)) *
          ((((L ^ d : ℕ) : ℝ) / (s : ℝ)) * max 0 (1 - 3 * b - heavyDensityFinite Φh)) := by
      have hvol_le : avgVol ≤ ((L ^ d : ℕ) : ℝ) := by
        simp only [avgVol]
        rw [div_le_iff₀ hSh_pos]
        calc ∑ τ ∈ shifts, ((O.image (· + τ)).card : ℝ)
            ≤ ∑ _τ ∈ shifts, ((L ^ d : ℕ) : ℝ) := Finset.sum_le_sum fun τ _ => by
              exact_mod_cast (Finset.card_le_univ _).trans_eq (card_univ_torus d L)
          _ = ((L ^ d : ℕ) : ℝ) * (shifts.card : ℝ) := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hfrac0 : 0 ≤ (((L ^ d : ℕ) : ℝ) - avgVol) / ((L ^ d : ℕ) : ℝ) :=
        div_nonneg (by linarith) hN.le
      have hmax_le : max 0 (((L ^ d : ℕ) : ℝ) * (1 - 3 * b - heavyDensityFinite Ξ)) ≤
          max 0 (avgOm - 3 * b * avgVol) +
          ((((L ^ d : ℕ) : ℝ) - avgVol) / ((L ^ d : ℕ) : ℝ)) *
            max 0 (((L ^ d : ℕ) : ℝ) * (1 - 3 * b - heavyDensityFinite Φh)) := by
        rw [hPen_split]
        have hmul_max : ((((L ^ d : ℕ) : ℝ) - avgVol) / ((L ^ d : ℕ) : ℝ)) *
            max 0 (((L ^ d : ℕ) : ℝ) * (1 - 3 * b - heavyDensityFinite Φh)) =
            max 0 (((((L ^ d : ℕ) : ℝ) - avgVol) / ((L ^ d : ℕ) : ℝ)) *
              (((L ^ d : ℕ) : ℝ) * (1 - 3 * b - heavyDensityFinite Φh))) := by
          rw [mul_max_of_nonneg _ _ hfrac0, mul_zero]
        rw [hmul_max]
        exact max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
          (add_le_add (le_max_right _ _) (le_max_right _ _))
      have hL : (((L ^ d : ℕ) : ℝ) / (s : ℝ)) * max 0 (1 - 3 * b - heavyDensityFinite Ξ) =
          ((1 : ℝ) / (s : ℝ)) * max 0 (((L ^ d : ℕ) : ℝ) * (1 - 3 * b - heavyDensityFinite Ξ)) := by
        have h1 : ((L ^ d : ℕ) : ℝ) * max 0 (1 - 3 * b - heavyDensityFinite Ξ) =
            max 0 (((L ^ d : ℕ) : ℝ) * (1 - 3 * b - heavyDensityFinite Ξ)) := by
          rw [mul_max_of_nonneg _ _ hN.le, mul_zero]
        rw [← h1]; ring
      have hR : (((L ^ d : ℕ) : ℝ) / (s : ℝ)) * max 0 (1 - 3 * b - heavyDensityFinite Φh) =
          ((1 : ℝ) / (s : ℝ)) * max 0 (((L ^ d : ℕ) : ℝ) * (1 - 3 * b - heavyDensityFinite Φh)) := by
        have h1 : ((L ^ d : ℕ) : ℝ) * max 0 (1 - 3 * b - heavyDensityFinite Φh) =
            max 0 (((L ^ d : ℕ) : ℝ) * (1 - 3 * b - heavyDensityFinite Φh)) := by
          rw [mul_max_of_nonneg _ _ hN.le, mul_zero]
        rw [← h1]; ring
      rw [hL, hR]
      have := mul_le_mul_of_nonneg_left hmax_le (div_nonneg zero_le_one hs_pos.le)
      linarith
    have hErr : (bdryCard O : ℝ) * elecDensityFinite Φh ≤
        C * b * ((s ^ (d - 1) : ℕ) : ℝ) * nO := by
      have hbdry_nat := bdryCard_unionCubes_le hs hdiv h3s Ocubes
      have hbdry_r : (bdryCard O : ℝ) ≤ 4 * (d : ℝ) * ((s ^ (d - 1) : ℕ) : ℝ) * nO := by
        have hcast : (bdryCard O : ℝ) ≤ ((4 * d * s ^ (d - 1) * QO.card : ℕ) : ℝ) := by
          exact_mod_cast hbdry_nat
        simp only [Nat.cast_mul, Nat.cast_ofNat] at hcast
        dsimp only [nO]; linarith
      have helec0 : 0 ≤ elecDensityFinite Φh := by
        refine div_nonneg (Finset.sum_nonneg fun W _ => mul_nonneg (Φh.heavyLaw_nonneg W) ?_) hN.le
        simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
        exact Finset.sum_nonneg fun x _ => posSemidef_diag_re_nonneg (Φh.dm_admissible W).1.1 x
      have hC20 : 20 * (d : ℝ) ≤ C := le_max_right _ _
      calc (bdryCard O : ℝ) * elecDensityFinite Φh
          ≤ (4 * (d : ℝ) * ((s ^ (d - 1) : ℕ) : ℝ) * nO) * (5 * b) :=
            mul_le_mul hbdry_r hΦh_elec helec0 (by positivity)
        _ = (20 * (d : ℝ)) * (b * ((s ^ (d - 1) : ℕ) : ℝ) * nO) := by ring
        _ ≤ C * (b * ((s ^ (d - 1) : ℕ) : ℝ) * nO) :=
            mul_le_mul_of_nonneg_right hC20 (by positivity)
        _ = C * b * ((s ^ (d - 1) : ℕ) : ℝ) * nO := by ring
    -- Final assembly
    have hRest_Φh : ((((L ^ d : ℕ) : ℝ) - avgVol) / ((L ^ d : ℕ) : ℝ)) *
          restrictedFh d L U T μ μL b s Φh =
        phiH d L U T μ μL b s * (((L ^ d : ℕ) : ℝ) - avgVol) := by
      rw [hΦh_min]; field_simp [hN.ne']
    have hRestΞ : restrictedFh d L U T μ μL b s Ξ ≤
        avgFh + ((1 : ℝ) / (s : ℝ)) * max 0 (avgOm - 3 * b * avgVol) +
        ((((L ^ d : ℕ) : ℝ) - avgVol) / ((L ^ d : ℕ) : ℝ)) * restrictedFh d L U T μ μL b s Φh +
        (bdryCard O : ℝ) * elecDensityFinite Φh := by
      unfold restrictedFh at *
      linarith
    rw [hRest_Φh] at hRestΞ
    linarith

/-! ### 5. Electron-Rich Gluing Construction and Proof of Proposition 4.1 -/

private lemma elecEnergy_remove_B_le {d L : ℕ} [NeZero L]
    (U : Repulsion) (hU : U.ge (16 * (d : ℝ))) (μ : ℝ) (hμ : μ < 2 * (d : ℝ))
    (φ : Torus d L → ℝ) (hφ : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (W B W_new : Finset (Torus d L)) (hBW : B ⊆ W)
    (hWnew : ∀ x, φ x ≠ 0 → (x ∈ W_new ↔ x ∈ W ∧ x ∉ B))
    (Γ : Matrix (Torus d L) (Torus d L) ℂ) (hΓ : AdmissibleDM U W Γ) :
    elecEnergy U μ W_new
        (diagReal φ * (projMatrix (Finset.univ \ B) * Γ * projMatrix (Finset.univ \ B)) * diagReal φ) -
      elecEnergy U μ W (diagReal φ * Γ * diagReal φ) ≤
    match U with
    | .finite u =>
        (8 * (d : ℝ) / u) *
          (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
            p.1 ∈ B ∧ p.2 ∉ B ∧ torusAdj p.1 p.2 ∧ φ p.2 ≠ 0).card : ℝ)
    | .infinite => 0 := by
  let Bc := Finset.univ \ B
  cases U with
  | infinite =>
    -- At U = ∞, Γ vanishes on W × Λ and Λ × W, and B ⊆ W, so removing B changes nothing
    have hEqM : projMatrix Bc * Γ * projMatrix Bc = Γ := by
      ext x y
      rw [projMatrix_mul_matrix_mul_projMatrix_apply]
      by_cases hx : x ∈ Bc <;> by_cases hy : y ∈ Bc
      · simp [hx, hy]
      · simp only [hx, hy, and_false, ↓reduceIte]
        have hyB : y ∈ B := by simpa [Bc] using hy
        have hHerm := congr_fun (congr_fun hΓ.1.1.1 x) y
        simp only [Matrix.conjTranspose_apply] at hHerm
        rw [← hHerm, hΓ.2 rfl y (hBW hyB) x, star_zero]
      · simp only [hx, hy, false_and, ↓reduceIte]
        have hxB : x ∈ B := by simpa [Bc] using hx
        exact (hΓ.2 rfl x (hBW hxB) y).symm
      · simp only [hx, hy, and_false, ↓reduceIte]
        have hxB : x ∈ B := by simpa [Bc] using hx
        exact (hΓ.2 rfl x (hBW hxB) y).symm
    rw [hEqM]
    simp [elecEnergy]
  | finite u =>
    have hu16 : 16 * (d : ℝ) ≤ u := hU
    by_cases hd0 : d = 0
    · subst hd0
      have hsub : ∀ x y : Torus 0 L, ¬ torusAdj x y := fun x y ⟨j, _⟩ => Fin.elim0 j
      have hHop0 : hoppingMatrix 0 L = 0 := by ext x y; simp [hoppingMatrix, hsub x y]
      have hmu_neg : μ < 0 := by simpa using hμ
      have hu0 : 0 ≤ u := by simpa using hu16
      have hdiag : ∀ x, 0 ≤ (Γ x x).re := fun x => posSemidef_diag_re_nonneg hΓ.1.1 x
      have hDiff : elecEnergy (.finite u) μ W_new
            (diagReal φ * (projMatrix Bc * Γ * projMatrix Bc) * diagReal φ) -
          elecEnergy (.finite u) μ W (diagReal φ * Γ * diagReal φ) =
          (μ - u) * ∑ x ∈ B, (φ x) ^ 2 * (Γ x x).re := by
        unfold elecEnergy
        dsimp only
        rw [hHop0, zero_sub, neg_mul, neg_mul, Matrix.trace_neg, Matrix.trace_neg,
          Complex.neg_re, Complex.neg_re, Matrix.smul_mul, Matrix.smul_mul, one_mul, one_mul,
          Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.mul_re,
          Complex.mul_re, diagReal_mul_trace_re, diagReal_mul_trace_re]
        simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          projMatrix_mul_matrix_mul_projMatrix_apply, diagReal_mul_matrix_mul_diagReal_apply]
        have h1 : (∑ x : Torus 0 L, (φ x) ^ 2 * ((if x ∈ Bc ∧ x ∈ Bc then Γ x x else 0).re)) -
            (∑ x : Torus 0 L, (φ x) ^ 2 * (Γ x x).re) = -∑ x ∈ B, (φ x) ^ 2 * (Γ x x).re := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_subset (Finset.subset_univ B)]
          · refine Finset.sum_congr rfl fun x hx => by
              have hBc : x ∉ Bc := fun h => (Finset.mem_sdiff.mp h).2 hx
              rw [if_neg (by tauto), Complex.zero_re, mul_zero, zero_sub]
          · intro x _ hx
            have hBc : x ∈ Bc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
            rw [if_pos ⟨hBc, hBc⟩, sub_self]
        have h2 : (∑ x ∈ W_new, ((φ x : ℂ) * (if x ∈ Bc ∧ x ∈ Bc then Γ x x else 0) * (φ x : ℂ)).re) -
            (∑ x ∈ W, ((φ x : ℂ) * Γ x x * (φ x : ℂ)).re) =
            -∑ x ∈ B, (φ x) ^ 2 * (Γ x x).re := by
          have hre : ∀ x (z : ℂ), ((φ x : ℂ) * z * (φ x : ℂ)).re = (φ x) ^ 2 * z.re := fun x z => by
            simp [Complex.mul_re]; ring
          simp_rw [hre]
          have hto : ∀ (S : Finset (Torus 0 L)) (g : Torus 0 L → ℝ),
              ∑ x ∈ S, g x = ∑ x : Torus 0 L, if x ∈ S then g x else 0 := fun S g => by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [hto W_new, hto W, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
            ← Finset.sum_subset (Finset.subset_univ B)]
          · refine Finset.sum_congr rfl fun x hx => ?_
            have hBc : x ∉ Bc := fun h => (Finset.mem_sdiff.mp h).2 hx
            have hnot : ¬(x ∈ Bc ∧ x ∈ Bc) := fun h => hBc h.1
            have hxW : x ∈ W := hBW hx
            simp only [hnot, ↓reduceIte, Complex.zero_re, mul_zero, ite_self, hxW, zero_sub]
          · intro x _ hxB
            have hBc : x ∈ Bc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxB⟩
            have hcond : x ∈ Bc ∧ x ∈ Bc := ⟨hBc, hBc⟩
            simp only [hcond, and_self, ↓reduceIte]
            by_cases hφ0 : φ x = 0
            · simp [hφ0]
            · have hiff : x ∈ W_new ↔ x ∈ W := by simpa [hxB] using hWnew x hφ0
              by_cases hxW : x ∈ W
              · rw [if_pos (hiff.mpr hxW), if_pos hxW, sub_self]
              · rw [if_neg (mt hiff.mp hxW), if_neg hxW, sub_self]
        have h1' : -(μ * ∑ x : Torus 0 L, (φ x) ^ 2 * (if x ∈ Bc ∧ x ∈ Bc then Γ x x else 0).re) -
            -(μ * ∑ x : Torus 0 L, (φ x) ^ 2 * (Γ x x).re) =
            μ * ∑ x ∈ B, (φ x) ^ 2 * (Γ x x).re := by
          have := congrArg (fun z => -μ * z) h1; linarith
        have h2' : u * ∑ x ∈ W_new, ((φ x : ℂ) * (if x ∈ Bc ∧ x ∈ Bc then Γ x x else 0) * (φ x : ℂ)).re -
            u * ∑ x ∈ W, ((φ x : ℂ) * Γ x x * (φ x : ℂ)).re =
            -u * ∑ x ∈ B, (φ x) ^ 2 * (Γ x x).re := by
          have := congrArg (fun z => u * z) h2; linarith
        linarith [h1', h2']
      rw [hDiff]
      have hnn : 0 ≤ ∑ x ∈ B, (φ x) ^ 2 * (Γ x x).re :=
        Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (hdiag x)
      simp only [Nat.cast_zero, mul_zero, zero_div, zero_mul]
      nlinarith
    · have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hd0)
      have hu_pos : 0 < u := by linarith
      let M := diagReal φ * Γ * diagReal φ
      have hM_psd : M.PosSemidef := by
        simpa [M, diagReal_conjTranspose] using hΓ.1.1.mul_mul_conjTranspose_same (diagReal φ)
      have hM_diag : ∀ x, (M x x).re = (φ x) ^ 2 * (Γ x x).re := fun x => by
        simp [M, diagReal_mul_matrix_mul_diagReal_apply, Complex.mul_re]; ring
      have hM_diag_le : ∀ x, (M x x).re ≤ 1 := fun x => by
        rw [hM_diag]
        have h1 := hφ x
        have h2 := isOneParticleDM_diag_re_le_one hΓ.1 x
        have h3 := posSemidef_diag_re_nonneg hΓ.1.1 x
        nlinarith [sq_nonneg (φ x), h1.1, h1.2]
      have hM_diag_nn : ∀ x, 0 ≤ (M x x).re := fun x => posSemidef_diag_re_nonneg hM_psd x
      have hM_sub : diagReal φ * (projMatrix Bc * Γ * projMatrix Bc) * diagReal φ =
          projMatrix Bc * M * projMatrix Bc := by
        ext x y
        simp only [M, diagReal_mul_matrix_mul_diagReal_apply, projMatrix_mul_matrix_mul_projMatrix_apply]
        by_cases hx : x ∈ Bc <;> by_cases hy : y ∈ Bc <;> simp [hx, hy]
      rw [hM_sub]
      -- Exact decomposition of elecEnergy difference
      have hDiff_exact : elecEnergy (.finite u) μ W_new (projMatrix Bc * M * projMatrix Bc) -
          elecEnergy (.finite u) μ W M =
          (∑ x : Torus d L, ∑ y : Torus d L,
            if torusAdj x y ∧ (x ∈ B ∨ y ∈ B) then (M y x).re else 0) +
          (μ - u) * ∑ x ∈ B, (M x x).re := by
        unfold elecEnergy
        have hHopDiff : ((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) *
              (projMatrix Bc * M * projMatrix Bc)).trace.re -
            ((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) * M).trace.re =
            (∑ x : Torus d L, ∑ y : Torus d L,
              if torusAdj x y ∧ (x ∈ B ∨ y ∈ B) then (M y x).re else 0) +
            μ * ∑ x ∈ B, (M x x).re := by
          simp only [sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.smul_mul, one_mul,
            Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          have hH : (hoppingMatrix d L * (projMatrix Bc * M * projMatrix Bc)).trace.re -
              (hoppingMatrix d L * M).trace.re =
              ∑ x, ∑ y, if torusAdj x y ∧ (x ∈ B ∨ y ∈ B) then (M y x).re else 0 := by
            rw [Matrix.trace, Matrix.trace, Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Matrix.diag_apply, Matrix.diag_apply, Matrix.mul_apply, Matrix.mul_apply,
              Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [projMatrix_mul_matrix_mul_projMatrix_apply]
            have hBx : x ∈ Bc ↔ x ∉ B := by simp [Bc]
            have hBy : y ∈ Bc ↔ y ∉ B := by simp [Bc]
            by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> by_cases hadj : torusAdj x y <;>
              (simp [hBx, hBy, hx, hy, hadj, hoppingMatrix, Complex.neg_re, sub_neg_eq_add, neg_mul,
                one_mul, sub_self]; try ring)
          have hT : (projMatrix Bc * M * projMatrix Bc).trace.re - M.trace.re =
              -∑ x ∈ B, (M x x).re := by
            rw [projMatrix_mul_projMatrix_trace, projMatrix_mul_trace_re]
            simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
            rw [← Finset.sum_add_sum_compl B (fun x => (M x x).re)]
            have hBc_eq : Bc = Bᶜ := by ext x; simp [Bc]
            rw [hBc_eq]; ring
          have hT' := congrArg (fun z => -μ * z) hT
          linarith [hH, hT']
        have hUDiff : u * (∑ x ∈ W_new, ((projMatrix Bc * M * projMatrix Bc) x x).re) -
            u * (∑ x ∈ W, (M x x).re) = -u * ∑ x ∈ B, (M x x).re := by
          rw [← mul_sub]
          have hsum : (∑ x ∈ W_new, ((projMatrix Bc * M * projMatrix Bc) x x).re) -
              (∑ x ∈ W, (M x x).re) = -∑ x ∈ B, (M x x).re := by
            have hto : ∀ (S : Finset (Torus d L)) (g : Torus d L → ℝ),
                ∑ x ∈ S, g x = ∑ x : Torus d L, if x ∈ S then g x else 0 := fun S g => by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            rw [hto W_new, hto W, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
              ← Finset.sum_subset (Finset.subset_univ B)]
            · refine Finset.sum_congr rfl fun x hx => ?_
              have hBc : x ∉ Bc := by simp [Bc, hx]
              simp [projMatrix_mul_matrix_mul_projMatrix_apply, hBc, hBW hx, zero_sub]
            · intro x _ hxB
              have hBc : x ∈ Bc := by simp [Bc, hxB]
              by_cases hφ0 : φ x = 0
              · simp [M, diagReal_mul_matrix_mul_diagReal_apply, hφ0, projMatrix_mul_matrix_mul_projMatrix_apply]
              · have hiff : x ∈ W_new ↔ x ∈ W := by simpa [hxB] using hWnew x hφ0
                by_cases hxW : x ∈ W <;> simp [projMatrix_mul_matrix_mul_projMatrix_apply, hBc, hxW, hiff, sub_self]
          rw [hsum]; ring
        dsimp only at *; linarith
      rw [hDiff_exact]
      -- Split hopping sum into (B × B), (B × Bᶜ), (Bᶜ × B)
      have hSplit : (∑ x : Torus d L, ∑ y : Torus d L,
            if torusAdj x y ∧ (x ∈ B ∨ y ∈ B) then (M y x).re else 0) =
          (∑ x ∈ B, ∑ y ∈ B, if torusAdj x y then (M y x).re else 0) +
          2 * (∑ x ∈ B, ∑ y ∈ Bc, if torusAdj x y ∧ φ y ≠ 0 then (M y x).re else 0) := by
        have hHerm : ∀ x y, (M y x).re = (M x y).re := fun x y => by
          have := congr_fun (congr_fun hM_psd.1 x) y
          simp only [Matrix.conjTranspose_apply, Complex.star_def] at this
          rw [← this, Complex.conj_re]
        have hZero_φ : ∀ x y, φ y = 0 → (M y x).re = 0 := fun x y h => by
          simp [M, diagReal_mul_matrix_mul_diagReal_apply, h]
        have h1 : ∀ x y, (if torusAdj x y ∧ (x ∈ B ∨ y ∈ B) then (M y x).re else 0) =
            (if x ∈ B ∧ y ∈ B ∧ torusAdj x y then (M y x).re else 0) +
            (if x ∈ B ∧ y ∈ Bc ∧ torusAdj x y ∧ φ y ≠ 0 then (M y x).re else 0) +
            (if x ∈ Bc ∧ y ∈ B ∧ torusAdj x y ∧ φ x ≠ 0 then (M y x).re else 0) := by
          intro x y
          have hBx : x ∈ Bc ↔ x ∉ B := by simp [Bc]
          have hBy : y ∈ Bc ↔ y ∉ B := by simp [Bc]
          by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> by_cases hadj : torusAdj x y
          · simp [hBx, hBy, hx, hy, hadj]
          · simp [hBx, hBy, hx, hy, hadj]
          · by_cases hφy : φ y = 0
            · simp [hBx, hBy, hx, hy, hadj, hφy, hZero_φ x y hφy]
            · simp [hBx, hBy, hx, hy, hadj, hφy]
          · simp [hBx, hBy, hx, hy, hadj]
          · by_cases hφx : φ x = 0
            · have : (M y x).re = 0 := by rw [hHerm]; exact hZero_φ y x hφx
              simp [hBx, hBy, hx, hy, hadj, hφx, this]
            · simp [hBx, hBy, hx, hy, hadj, hφx]
          · simp [hBx, hBy, hx, hy, hadj]
          · simp [hBx, hBy, hx, hy, hadj]
          · simp [hBx, hBy, hx, hy, hadj]
        simp_rw [h1, Finset.sum_add_distrib]
        have hA : (∑ x, ∑ y, if x ∈ B ∧ y ∈ B ∧ torusAdj x y then (M y x).re else 0) =
            ∑ x ∈ B, ∑ y ∈ B, if torusAdj x y then (M y x).re else 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ B)]
          · refine Finset.sum_congr rfl fun x hx => ?_
            rw [← Finset.sum_subset (Finset.subset_univ B)]
            · refine Finset.sum_congr rfl fun y hy => by simp [hx, hy]
            · intro y _ hy; simp [hy]
          · intro x _ hx; simp [hx]
        have hB1 : (∑ x, ∑ y, if x ∈ B ∧ y ∈ Bc ∧ torusAdj x y ∧ φ y ≠ 0 then (M y x).re else 0) =
            ∑ x ∈ B, ∑ y ∈ Bc, if torusAdj x y ∧ φ y ≠ 0 then (M y x).re else 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ B)]
          · refine Finset.sum_congr rfl fun x hx => ?_
            rw [← Finset.sum_subset (Finset.subset_univ Bc)]
            · refine Finset.sum_congr rfl fun y hy => by simp [hx, hy]
            · intro y _ hy; simp [hy]
          · intro x _ hx; simp [hx]
        have hB2 : (∑ x, ∑ y, if x ∈ Bc ∧ y ∈ B ∧ torusAdj x y ∧ φ x ≠ 0 then (M y x).re else 0) =
            ∑ x ∈ B, ∑ y ∈ Bc, if torusAdj x y ∧ φ y ≠ 0 then (M y x).re else 0 := by
          rw [Finset.sum_comm, ← Finset.sum_subset (Finset.subset_univ B)]
          · refine Finset.sum_congr rfl fun x hx => ?_
            rw [← Finset.sum_subset (Finset.subset_univ Bc)]
            · refine Finset.sum_congr rfl fun y hy => by
                by_cases hadj : torusAdj y x
                · simp [hx, hy, hadj, torusAdj_symm hadj, hHerm]
                · have h' : ¬ torusAdj x y := fun h => hadj (torusAdj_symm h)
                  simp [hx, hy, hadj, h']
            · intro y _ hy; simp [hy]
          · intro x _ hx; simp [hx]
        rw [hA, hB1, hB2]; ring
      -- Bound B × B terms by 2d ∑_{x∈B} (M x x).re
      have hBB : ∑ x ∈ B, ∑ y ∈ B, (if torusAdj x y then (M y x).re else 0) ≤
          2 * (d : ℝ) * ∑ x ∈ B, (M x x).re := by
        calc ∑ x ∈ B, ∑ y ∈ B, (if torusAdj x y then (M y x).re else 0)
            ≤ ∑ x ∈ B, ∑ y ∈ B, (if torusAdj x y then (1 / 2 : ℝ) * ((M x x).re + (M y y).re) else 0) :=
              Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
                split_ifs
                · have h2 := posSemidef_two_mul_re_le hM_psd y x one_pos
                  simp only [one_mul, inv_one] at h2; linarith
                · exact le_rfl
          _ = ∑ x ∈ B, (M x x).re * ((B.filter fun y => torusAdj x y).card : ℝ) := by
              have hswap : (∑ x ∈ B, ∑ y ∈ B, if torusAdj x y then (M y y).re else 0) =
                  ∑ x ∈ B, ∑ y ∈ B, if torusAdj x y then (M x x).re else 0 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
                  by_cases h : torusAdj y x
                  · simp [h, torusAdj_symm h]
                  · have h' : ¬ torusAdj x y := fun hxy => h (torusAdj_symm hxy)
                    simp [h, h']
              have h1 : ∀ x y : Torus d L,
                  (if torusAdj x y then (1 / 2 : ℝ) * ((M x x).re + (M y y).re) else 0) =
                  (1 / 2 : ℝ) * (if torusAdj x y then (M x x).re else 0) +
                  (1 / 2 : ℝ) * (if torusAdj x y then (M y y).re else 0) := fun x y => by
                split_ifs <;> ring
              simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hswap]
              have : (1 / 2 : ℝ) * (∑ x ∈ B, ∑ y ∈ B, if torusAdj x y then (M x x).re else 0) +
                  (1 / 2 : ℝ) * (∑ x ∈ B, ∑ y ∈ B, if torusAdj x y then (M x x).re else 0) =
                  ∑ x ∈ B, ∑ y ∈ B, if torusAdj x y then (M x x).re else 0 := by ring
              rw [this]
              refine Finset.sum_congr rfl fun x _ => by
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ x ∈ B, (M x x).re * (2 * (d : ℝ)) := by
              refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hM_diag_nn x)
              have hle := (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ B))).trans
                (card_torusAdj_le x)
              exact_mod_cast hle
          _ = 2 * (d : ℝ) * ∑ x ∈ B, (M x x).re := by rw [← Finset.sum_mul, mul_comm]
      -- Bound 2 * B × Bc terms using a = u / (8 * d)
      have ha_pos : 0 < u / (8 * (d : ℝ)) := by positivity
      have hBBc : 2 * (∑ x ∈ B, ∑ y ∈ Bc, if torusAdj x y ∧ φ y ≠ 0 then (M y x).re else 0) ≤
          (u / 4) * ∑ x ∈ B, (M x x).re +
          (8 * (d : ℝ) / u) *
            (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
              p.1 ∈ B ∧ p.2 ∉ B ∧ torusAdj p.1 p.2 ∧ φ p.2 ≠ 0).card : ℝ) := by
        have hstep : ∀ x ∈ B, ∀ y ∈ Bc,
            2 * (if torusAdj x y ∧ φ y ≠ 0 then (M y x).re else 0) ≤
              (if torusAdj x y ∧ φ y ≠ 0 then
                (u / (8 * (d : ℝ))) * (M x x).re + (8 * (d : ℝ) / u) else 0) := by
          intro x _ y _
          split_ifs
          · have h2 := posSemidef_two_mul_re_le hM_psd x y ha_pos
            have hHerm : (M y x).re = (M x y).re := by
              have := congr_fun (congr_fun hM_psd.1 x) y
              simp only [Matrix.conjTranspose_apply, Complex.star_def] at this
              rw [← this, Complex.conj_re]
            have hinv : (u / (8 * (d : ℝ)))⁻¹ = 8 * (d : ℝ) / u := by field_simp [hu_pos.ne', hd_pos.ne']
            rw [hinv] at h2
            nlinarith [hM_diag_le y, div_pos (by positivity : (0 : ℝ) < 8 * (d : ℝ)) hu_pos]
          · simp
        calc 2 * (∑ x ∈ B, ∑ y ∈ Bc, if torusAdj x y ∧ φ y ≠ 0 then (M y x).re else 0)
            = ∑ x ∈ B, ∑ y ∈ Bc, 2 * (if torusAdj x y ∧ φ y ≠ 0 then (M y x).re else 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => Finset.mul_sum ..
          _ ≤ ∑ x ∈ B, ∑ y ∈ Bc, (if torusAdj x y ∧ φ y ≠ 0 then
                (u / (8 * (d : ℝ))) * (M x x).re + (8 * (d : ℝ) / u) else 0) :=
              Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hstep x hx y hy
          _ = (∑ x ∈ B, ∑ y ∈ Bc, if torusAdj x y ∧ φ y ≠ 0 then (u / (8 * (d : ℝ))) * (M x x).re else 0) +
              (∑ x ∈ B, ∑ y ∈ Bc, if torusAdj x y ∧ φ y ≠ 0 then (8 * (d : ℝ) / u) else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
          _ ≤ (u / 4) * ∑ x ∈ B, (M x x).re +
              (8 * (d : ℝ) / u) * (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
                p.1 ∈ B ∧ p.2 ∉ B ∧ torusAdj p.1 p.2 ∧ φ p.2 ≠ 0).card : ℝ) := by
              refine add_le_add ?_ (le_of_eq ?_)
              · calc ∑ x ∈ B, ∑ y ∈ Bc, (if torusAdj x y ∧ φ y ≠ 0 then (u / (8 * (d : ℝ))) * (M x x).re else 0)
                    ≤ ∑ x ∈ B, ((Finset.univ.filter fun y => torusAdj x y).card : ℝ) *
                        ((u / (8 * (d : ℝ))) * (M x x).re) := by
                      refine Finset.sum_le_sum fun x _ => ?_
                      have hsub : (Bc.filter fun y => torusAdj x y ∧ φ y ≠ 0) ⊆
                          (Finset.univ.filter fun y => torusAdj x y) := fun y hy => by
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy.2.1
                      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
                      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
                        (mul_nonneg ha_pos.le (hM_diag_nn x))
                  _ ≤ ∑ x ∈ B, (2 * (d : ℝ)) * ((u / (8 * (d : ℝ))) * (M x x).re) :=
                      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
                        (by exact_mod_cast card_torusAdj_le x) (mul_nonneg ha_pos.le (hM_diag_nn x))
                  _ = (u / 4) * ∑ x ∈ B, (M x x).re := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by field_simp [hd_pos.ne']; ring
              · rw [← Finset.sum_product', Finset.sum_ite, Finset.sum_const_zero, add_zero,
                  Finset.sum_const, nsmul_eq_mul, mul_comm]
                congr 2
                congr 1
                ext p; simp [Bc, and_assoc]
      have hM_sum_nn : 0 ≤ ∑ x ∈ B, (M x x).re := Finset.sum_nonneg fun x _ => hM_diag_nn x
      have hcoef_neg : 2 * (d : ℝ) + u / 4 + (μ - u) ≤ 0 := by linarith
      rw [hSplit]
      nlinarith

private noncomputable def gluedStateE {d L : ℕ} [NeZero L] {U : Repulsion}
    (O : Finset (Torus d L)) (w : ℕ) (hw : 1 ≤ w) (T μ : ℝ) (hT : 0 < T) (hL : 3 ≤ L)
    (τ : Torus d L) (hU : O.image (· + τ) ≠ Finset.univ)
    (f Φ : State d L U) (t : Torus d L) : State d L U :=
  let Oτ := O.image (· + τ)
  let φ := gasPhi O w τ
  let φ' := gasPhiPrime O w τ
  let ψ := gasCutoff O w τ
  let X : Finset (Torus d L) := Finset.univ.filter fun x => 2 * w ≤ distToComp Oτ x
  let X' : Finset (Torus d L) := Finset.univ.filter fun x => distToComp Oτ x = 0
  let Y : Finset (Torus d L) := Finset.univ.filter fun x => w < distToComp Oτ x ∧ distToComp Oτ x < 2 * w
  let Y' : Finset (Torus d L) := Finset.univ.filter fun x => 0 < distToComp Oτ x ∧ distToComp Oτ x < w
  let γ := freeGasDM d L T μ
  let Φt := translateState Φ t
  let PX := marginalLaw f.heavyLaw X
  let PX' := marginalLaw Φt.heavyLaw X'
  have hdisj : Disjoint X X' := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [X, X', Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    omega
  have hγDM : IsOneParticleDM γ := (freeGasDM_diag_identity hL T hT μ).1
  { heavyLaw := fun W => if W ⊆ X ∪ X' then PX (W ∩ X) * PX' (W ∩ X') else 0
    heavyLaw_nonneg := fun W => by
      split_ifs
      · exact mul_nonneg (marginalLaw_nonneg f.heavyLaw f.heavyLaw_nonneg X _)
          (marginalLaw_nonneg Φt.heavyLaw Φt.heavyLaw_nonneg X' _)
      · exact le_rfl
    heavyLaw_sum := (shannonEnt_product_disjoint hdisj PX PX'
      (marginalLaw_eq_zero_of_not_subset f.heavyLaw X)
      (marginalLaw_eq_zero_of_not_subset Φt.heavyLaw X')
      (marginalLaw_sum f.heavyLaw f.heavyLaw_sum X)
      (marginalLaw_sum Φt.heavyLaw Φt.heavyLaw_sum X')).1
    dm := fun W =>
      if W ⊆ X ∪ X' then
        let ΓX :=
          if PX (W ∩ X) = 0 then 0
          else ∑ W₁ : Finset (Torus d L),
            if W₁ ∩ X = W ∩ X then
              let B := W₁ ∩ Y
              ((f.heavyLaw W₁ / PX (W ∩ X) : ℝ) : ℂ) •
                (diagReal φ * (projMatrix (Finset.univ \ B) * f.dm W₁ * projMatrix (Finset.univ \ B) +
                  projMatrix B * γ * projMatrix B) * diagReal φ)
            else 0
        let ΓX' :=
          if PX' (W ∩ X') = 0 then 0
          else ∑ W₂ : Finset (Torus d L),
            if W₂ ∩ X' = W ∩ X' then
              let B' := W₂ ∩ Y'
              ((Φt.heavyLaw W₂ / PX' (W ∩ X') : ℝ) : ℂ) •
                (diagReal φ' * (projMatrix (Finset.univ \ B') * Φt.dm W₂ * projMatrix (Finset.univ \ B') +
                  projMatrix B' * γ * projMatrix B') * diagReal φ')
            else 0
        ΓX + diagReal ψ * γ * diagReal ψ + ΓX'
      else 0
    dm_admissible := fun W => by
      dsimp only
      by_cases hWsub : W ⊆ X ∪ X'
      · simp only [hWsub, ↓reduceIte]
        let α : Finset (Torus d L) → ℝ := fun W₁ =>
          if PX (W ∩ X) = 0 then 0 else if W₁ ∩ X = W ∩ X then f.heavyLaw W₁ / PX (W ∩ X) else 0
        let β : Finset (Torus d L) → ℝ := fun W₂ =>
          if PX' (W ∩ X') = 0 then 0 else if W₂ ∩ X' = W ∩ X' then Φt.heavyLaw W₂ / PX' (W ∩ X') else 0
        have hα0 : ∀ W₁, 0 ≤ α W₁ := fun W₁ => by
          simp only [α]; split_ifs
          · exact le_rfl
          · exact div_nonneg (f.heavyLaw_nonneg W₁) (marginalLaw_nonneg f.heavyLaw f.heavyLaw_nonneg X _)
          · exact le_rfl
        have hβ0 : ∀ W₂, 0 ≤ β W₂ := fun W₂ => by
          simp only [β]; split_ifs
          · exact le_rfl
          · exact div_nonneg (Φt.heavyLaw_nonneg W₂) (marginalLaw_nonneg Φt.heavyLaw Φt.heavyLaw_nonneg X' _)
          · exact le_rfl
        have hα_sum : ∑ W₁, α W₁ ≤ 1 := by
          by_cases h0 : PX (W ∩ X) = 0
          · simp [α, h0]
          · have : ∑ W₁, α W₁ = (∑ W₁, if W₁ ∩ X = W ∩ X then f.heavyLaw W₁ else 0) / PX (W ∩ X) := by
              simp only [α, h0, ↓reduceIte, Finset.sum_div]
              refine Finset.sum_congr rfl fun W₁ _ => by split_ifs <;> simp
            rw [this]; exact le_of_eq (div_self h0)
        have hβ_sum : ∑ W₂, β W₂ ≤ 1 := by
          by_cases h0 : PX' (W ∩ X') = 0
          · simp [β, h0]
          · have : ∑ W₂, β W₂ = (∑ W₂, if W₂ ∩ X' = W ∩ X' then Φt.heavyLaw W₂ else 0) / PX' (W ∩ X') := by
              simp only [β, h0, ↓reduceIte, Finset.sum_div]
              refine Finset.sum_congr rfl fun W₂ _ => by split_ifs <;> simp
            rw [this]; exact le_of_eq (div_self h0)
        let ι := (Finset (Torus d L) × Bool) ⊕ Unit ⊕ (Finset (Torus d L) × Bool)
        let φI : ι → Torus d L → ℝ :=
          Sum.elim
            (fun p x => if p.2 then (if x ∈ p.1 ∩ Y then Real.sqrt (α p.1) * φ x else 0)
              else (if x ∉ p.1 ∩ Y then Real.sqrt (α p.1) * φ x else 0))
            (Sum.elim (fun _ x => ψ x)
              (fun p x => if p.2 then (if x ∈ p.1 ∩ Y' then Real.sqrt (β p.1) * φ' x else 0)
                else (if x ∉ p.1 ∩ Y' then Real.sqrt (β p.1) * φ' x else 0)))
        let ΓI : ι → Matrix (Torus d L) (Torus d L) ℂ :=
          Sum.elim (fun p => if p.2 then projMatrix (p.1 ∩ Y) * γ * projMatrix (p.1 ∩ Y) else f.dm p.1)
            (Sum.elim (fun _ => γ)
              (fun p => if p.2 then projMatrix (p.1 ∩ Y') * γ * projMatrix (p.1 ∩ Y') else Φt.dm p.1))
        have hsum_le : ∀ x : Torus d L, ∑ i : ι, (φI i x) ^ 2 ≤ 1 := by
          intro x
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
          have h1 : ∑ W₁, ∑ b : Bool, (φI (Sum.inl (W₁, b)) x) ^ 2 = (∑ W₁, α W₁) * (φ x) ^ 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun W₁ _ => ?_
            rw [Fintype.sum_bool]
            by_cases hx : x ∈ W₁ ∩ Y
            · simp only [φI, Sum.elim_inl, Bool.false_eq_true, hx, ↓reduceIte, not_true_eq_false,
                zero_pow (by norm_num : 2 ≠ 0), add_zero, mul_pow, Real.sq_sqrt (hα0 W₁)]
            · simp only [φI, Sum.elim_inl, Bool.false_eq_true, hx, ↓reduceIte, not_false_eq_true,
                zero_pow (by norm_num : 2 ≠ 0), zero_add, mul_pow, Real.sq_sqrt (hα0 W₁)]
          have h2 : ∑ W₂, ∑ b : Bool, (φI (Sum.inr (Sum.inr (W₂, b))) x) ^ 2 =
              (∑ W₂, β W₂) * (φ' x) ^ 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun W₂ _ => ?_
            rw [Fintype.sum_bool]
            by_cases hx : x ∈ W₂ ∩ Y'
            · simp only [φI, Sum.elim_inr, Bool.false_eq_true, hx, ↓reduceIte, not_true_eq_false,
                zero_pow (by norm_num : 2 ≠ 0), add_zero, mul_pow, Real.sq_sqrt (hβ0 W₂)]
            · simp only [φI, Sum.elim_inr, Bool.false_eq_true, hx, ↓reduceIte, not_false_eq_true,
                zero_pow (by norm_num : 2 ≠ 0), zero_add, mul_pow, Real.sq_sqrt (hβ0 W₂)]
          have h3 : ∑ _ : Unit, (φI (Sum.inr (Sum.inl ())) x) ^ 2 = (ψ x) ^ 2 := by simp [φI]
          rw [h1, h2, h3]
          have hsq1 := (gasCutoffs_props O w hw τ x).2.2.2
          have : (∑ W₁, α W₁) * (φ x) ^ 2 ≤ (φ x) ^ 2 := by nlinarith [sq_nonneg (φ x)]
          have : (∑ W₂, β W₂) * (φ' x) ^ 2 ≤ (φ' x) ^ 2 := by nlinarith [sq_nonneg (φ' x)]
          linarith
        have hDM := isOneParticleDM_diag_sum Finset.univ φI ΓI hsum_le (fun i _ => by
          rcases i with ⟨W₁, b⟩ | (_ | ⟨W₂, b⟩)
          · cases b
            · exact (f.dm_admissible W₁).1
            · exact isOneParticleDM_proj_mul _ hγDM
          · exact hγDM
          · cases b
            · exact (Φt.dm_admissible W₂).1
            · exact isOneParticleDM_proj_mul _ hγDM)
        have hEqM : ∑ i : ι, diagReal (φI i) * ΓI i * diagReal (φI i) =
            (if PX (W ∩ X) = 0 then 0 else ∑ W₁, if W₁ ∩ X = W ∩ X then
              ((f.heavyLaw W₁ / PX (W ∩ X) : ℝ) : ℂ) •
                (diagReal φ * (projMatrix (Finset.univ \ (W₁ ∩ Y)) * f.dm W₁ *
                  projMatrix (Finset.univ \ (W₁ ∩ Y)) +
                  projMatrix (W₁ ∩ Y) * γ * projMatrix (W₁ ∩ Y)) * diagReal φ) else 0) +
            diagReal ψ * γ * diagReal ψ +
            (if PX' (W ∩ X') = 0 then 0 else ∑ W₂, if W₂ ∩ X' = W ∩ X' then
              ((Φt.heavyLaw W₂ / PX' (W ∩ X') : ℝ) : ℂ) •
                (diagReal φ' * (projMatrix (Finset.univ \ (W₂ ∩ Y')) * Φt.dm W₂ *
                  projMatrix (Finset.univ \ (W₂ ∩ Y')) +
                  projMatrix (W₂ ∩ Y') * γ * projMatrix (W₂ ∩ Y')) * diagReal φ') else 0) := by
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
            ← add_assoc]
          congr 1
          · congr 1
            · by_cases h0 : PX (W ∩ X) = 0
              · simp only [h0, ↓reduceIte]
                refine Finset.sum_eq_zero fun W₁ _ => ?_
                rw [Fintype.sum_bool]
                ext x y; simp [φI, α, h0, diagReal_mul_matrix_mul_diagReal_apply]
              · simp only [h0, ↓reduceIte]
                refine Finset.sum_congr rfl fun W₁ _ => ?_
                rw [Fintype.sum_bool]
                ext x y
                simp only [Matrix.add_apply, diagReal_mul_matrix_mul_diagReal_apply]
                by_cases heq : W₁ ∩ X = W ∩ X
                · simp only [heq, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
                    diagReal_mul_matrix_mul_diagReal_apply, Matrix.add_apply,
                    projMatrix_mul_matrix_mul_projMatrix_apply]
                  have hsq : (Real.sqrt (f.heavyLaw W₁ / PX (W ∩ X)) : ℂ) *
                      (Real.sqrt (f.heavyLaw W₁ / PX (W ∩ X)) : ℂ) =
                      ((f.heavyLaw W₁ / PX (W ∩ X) : ℝ) : ℂ) := by
                    exact_mod_cast Real.mul_self_sqrt (div_nonneg (f.heavyLaw_nonneg W₁)
                      (marginalLaw_nonneg f.heavyLaw f.heavyLaw_nonneg X _))
                  by_cases hx : x ∈ W₁ ∩ Y
                  · by_cases hy : y ∈ W₁ ∩ Y
                    · simp only [φI, ΓI, Sum.elim_inl, Bool.false_eq_true, α, h0, heq, hx, hy, Finset.mem_sdiff,
                        Finset.mem_univ, true_and, not_true_eq_false, and_self, ↓reduceIte,
                        Complex.ofReal_zero, zero_mul, mul_zero, add_zero, zero_add,
                        Complex.ofReal_mul, projMatrix_mul_matrix_mul_projMatrix_apply]
                      dsimp only [PX, φ, γ] at hsq ⊢
                      calc _ = (Real.sqrt (f.heavyLaw W₁ / marginalLaw f.heavyLaw X (W ∩ X)) : ℂ) *
                              (Real.sqrt (f.heavyLaw W₁ / marginalLaw f.heavyLaw X (W ∩ X)) : ℂ) *
                              ((gasPhi O w τ x : ℂ) * freeGasDM d L T μ x y * (gasPhi O w τ y : ℂ)) := by ring
                        _ = _ := by rw [hsq]
                    · simp only [φI, ΓI, Sum.elim_inl, Bool.false_eq_true, hx, hy, ↓reduceIte,
                        Finset.mem_sdiff, Finset.mem_univ, true_and, and_false, false_and,
                        not_true_eq_false, not_false_eq_true, Complex.ofReal_zero, zero_mul,
                        mul_zero, add_zero, zero_add]
                  · by_cases hy : y ∈ W₁ ∩ Y
                    · simp only [φI, ΓI, Sum.elim_inl, Bool.false_eq_true, hx, hy, ↓reduceIte,
                        Finset.mem_sdiff, Finset.mem_univ, true_and, and_false, false_and,
                        not_true_eq_false, not_false_eq_true, Complex.ofReal_zero, zero_mul,
                        mul_zero, add_zero, zero_add]
                    · simp only [φI, ΓI, Sum.elim_inl, Bool.false_eq_true, α, h0, heq, hx, hy, Finset.mem_sdiff,
                        Finset.mem_univ, true_and, not_false_eq_true, and_self, ↓reduceIte,
                        Complex.ofReal_zero, zero_mul, mul_zero, add_zero, zero_add,
                        Complex.ofReal_mul, projMatrix_mul_matrix_mul_projMatrix_apply]
                      dsimp only [PX, φ] at hsq ⊢
                      calc _ = (Real.sqrt (f.heavyLaw W₁ / marginalLaw f.heavyLaw X (W ∩ X)) : ℂ) *
                              (Real.sqrt (f.heavyLaw W₁ / marginalLaw f.heavyLaw X (W ∩ X)) : ℂ) *
                              ((gasPhi O w τ x : ℂ) * f.dm W₁ x y * (gasPhi O w τ y : ℂ)) := by ring
                        _ = _ := by rw [hsq]
                · simp [φI, α, h0, heq]
            · simp [φI, ΓI]
          · by_cases h0 : PX' (W ∩ X') = 0
            · simp only [h0, ↓reduceIte]
              refine Finset.sum_eq_zero fun W₂ _ => ?_
              rw [Fintype.sum_bool]
              ext x y; simp [φI, β, h0, diagReal_mul_matrix_mul_diagReal_apply]
            · simp only [h0, ↓reduceIte]
              refine Finset.sum_congr rfl fun W₂ _ => ?_
              rw [Fintype.sum_bool]
              ext x y
              simp only [Matrix.add_apply, diagReal_mul_matrix_mul_diagReal_apply]
              by_cases heq : W₂ ∩ X' = W ∩ X'
              · simp only [heq, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
                  diagReal_mul_matrix_mul_diagReal_apply, Matrix.add_apply,
                  projMatrix_mul_matrix_mul_projMatrix_apply]
                have hsq : (Real.sqrt (Φt.heavyLaw W₂ / PX' (W ∩ X')) : ℂ) *
                    (Real.sqrt (Φt.heavyLaw W₂ / PX' (W ∩ X')) : ℂ) =
                    ((Φt.heavyLaw W₂ / PX' (W ∩ X') : ℝ) : ℂ) := by
                  exact_mod_cast Real.mul_self_sqrt (div_nonneg (Φt.heavyLaw_nonneg W₂)
                    (marginalLaw_nonneg Φt.heavyLaw Φt.heavyLaw_nonneg X' _))
                by_cases hx : x ∈ W₂ ∩ Y'
                · by_cases hy : y ∈ W₂ ∩ Y'
                  · simp only [φI, ΓI, Sum.elim_inr, Bool.false_eq_true, β, h0, heq, hx, hy, Finset.mem_sdiff,
                      Finset.mem_univ, true_and, not_true_eq_false, and_self, ↓reduceIte,
                      Complex.ofReal_zero, zero_mul, mul_zero, add_zero, zero_add,
                      Complex.ofReal_mul, projMatrix_mul_matrix_mul_projMatrix_apply]
                    dsimp only [PX', Φt, φ', γ] at hsq ⊢
                    calc _ = (Real.sqrt ((translateState Φ t).heavyLaw W₂ / marginalLaw (translateState Φ t).heavyLaw X' (W ∩ X')) : ℂ) *
                            (Real.sqrt ((translateState Φ t).heavyLaw W₂ / marginalLaw (translateState Φ t).heavyLaw X' (W ∩ X')) : ℂ) *
                            ((gasPhiPrime O w τ x : ℂ) * freeGasDM d L T μ x y * (gasPhiPrime O w τ y : ℂ)) := by ring
                      _ = _ := by rw [hsq]
                  · simp only [φI, ΓI, Sum.elim_inr, Bool.false_eq_true, hx, hy, ↓reduceIte,
                      Finset.mem_sdiff, Finset.mem_univ, true_and, and_false, false_and,
                      not_true_eq_false, not_false_eq_true, Complex.ofReal_zero, zero_mul,
                      mul_zero, add_zero, zero_add]
                · by_cases hy : y ∈ W₂ ∩ Y'
                  · simp only [φI, ΓI, Sum.elim_inr, Bool.false_eq_true, hx, hy, ↓reduceIte,
                      Finset.mem_sdiff, Finset.mem_univ, true_and, and_false, false_and,
                      not_true_eq_false, not_false_eq_true, Complex.ofReal_zero, zero_mul,
                      mul_zero, add_zero, zero_add]
                  · simp only [φI, ΓI, Sum.elim_inr, Bool.false_eq_true, β, h0, heq, hx, hy, Finset.mem_sdiff,
                      Finset.mem_univ, true_and, not_false_eq_true, and_self, ↓reduceIte,
                      Complex.ofReal_zero, zero_mul, mul_zero, add_zero, zero_add,
                      Complex.ofReal_mul, projMatrix_mul_matrix_mul_projMatrix_apply]
                    dsimp only [PX', Φt, φ'] at hsq ⊢
                    calc _ = (Real.sqrt ((translateState Φ t).heavyLaw W₂ / marginalLaw (translateState Φ t).heavyLaw X' (W ∩ X')) : ℂ) *
                            (Real.sqrt ((translateState Φ t).heavyLaw W₂ / marginalLaw (translateState Φ t).heavyLaw X' (W ∩ X')) : ℂ) *
                            ((gasPhiPrime O w τ x : ℂ) * (translateState Φ t).dm W₂ x y * (gasPhiPrime O w τ y : ℂ)) := by ring
                      _ = _ := by rw [hsq]
              · simp [φI, β, h0, heq]
        refine ⟨hEqM ▸ hDM, ?_⟩
        intro hUinf x hxW y
        have hxU : x ∈ X ∪ X' := hWsub hxW
        rcases Finset.mem_union.mp hxU with hxX | hxX'
        · have hv : 2 * w ≤ distToComp Oτ x := (Finset.mem_filter.mp hxX).2
          have hv' : w ≤ distToComp Oτ x := by omega
          have hψ0 : ψ x = 0 := gasCutoff_eq_zero_of_ge hw hv
          have hφ'0 : φ' x = 0 := gasPhiPrime_eq_zero_of_ge hw hv'
          have hxY : x ∉ Y := by simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          simp only [Matrix.add_apply, diagReal_mul_matrix_mul_diagReal_apply, hψ0, Complex.ofReal_zero,
            zero_mul, add_zero]
          have h2 : (if PX' (W ∩ X') = 0 then (0 : Matrix (Torus d L) (Torus d L) ℂ) else
              ∑ W₂, if W₂ ∩ X' = W ∩ X' then ((Φt.heavyLaw W₂ / PX' (W ∩ X') : ℝ) : ℂ) •
                (diagReal φ' * (projMatrix (Finset.univ \ (W₂ ∩ Y')) * Φt.dm W₂ *
                  projMatrix (Finset.univ \ (W₂ ∩ Y')) +
                  projMatrix (W₂ ∩ Y') * γ * projMatrix (W₂ ∩ Y')) * diagReal φ') else 0) x y = 0 := by
            split_ifs
            · rfl
            · simp only [Matrix.sum_apply]
              refine Finset.sum_eq_zero fun W₂ _ => ?_
              split_ifs
              · simp [Matrix.smul_apply, diagReal_mul_matrix_mul_diagReal_apply, hφ'0]
              · rfl
          have h1 : (if PX (W ∩ X) = 0 then (0 : Matrix (Torus d L) (Torus d L) ℂ) else
              ∑ W₁, if W₁ ∩ X = W ∩ X then ((f.heavyLaw W₁ / PX (W ∩ X) : ℝ) : ℂ) •
                (diagReal φ * (projMatrix (Finset.univ \ (W₁ ∩ Y)) * f.dm W₁ *
                  projMatrix (Finset.univ \ (W₁ ∩ Y)) +
                  projMatrix (W₁ ∩ Y) * γ * projMatrix (W₁ ∩ Y)) * diagReal φ) else 0) x y = 0 := by
            split_ifs
            · rfl
            · simp only [Matrix.sum_apply]
              refine Finset.sum_eq_zero fun W₁ _ => ?_
              split_ifs with heq
              · have hxW1 : x ∈ W₁ := (Finset.mem_inter.mp (heq.symm ▸ Finset.mem_inter.mpr ⟨hxW, hxX⟩)).1
                have hxB : x ∉ W₁ ∩ Y := fun h => hxY (Finset.mem_inter.mp h).2
                simp [Matrix.smul_apply, diagReal_mul_matrix_mul_diagReal_apply, Matrix.add_apply,
                  projMatrix_mul_matrix_mul_projMatrix_apply, hxB, (f.dm_admissible W₁).2 hUinf x hxW1 y]
              · rfl
          rw [h1, h2, add_zero]
        · have hv : distToComp Oτ x = 0 := (Finset.mem_filter.mp hxX').2
          have hv' : distToComp Oτ x ≤ w := by omega
          have hψ0 : ψ x = 0 := gasCutoff_eq_zero_of_zero hw hU hv
          have hφ0 : φ x = 0 := gasPhi_eq_zero_of_le hw hU hv'
          have hxY' : x ∉ Y' := by simp only [Y', Finset.mem_filter, Finset.mem_univ, true_and]; omega
          simp only [Matrix.add_apply, diagReal_mul_matrix_mul_diagReal_apply, hψ0, Complex.ofReal_zero,
            zero_mul, add_zero]
          have h1 : (if PX (W ∩ X) = 0 then (0 : Matrix (Torus d L) (Torus d L) ℂ) else
              ∑ W₁, if W₁ ∩ X = W ∩ X then ((f.heavyLaw W₁ / PX (W ∩ X) : ℝ) : ℂ) •
                (diagReal φ * (projMatrix (Finset.univ \ (W₁ ∩ Y)) * f.dm W₁ *
                  projMatrix (Finset.univ \ (W₁ ∩ Y)) +
                  projMatrix (W₁ ∩ Y) * γ * projMatrix (W₁ ∩ Y)) * diagReal φ) else 0) x y = 0 := by
            split_ifs
            · rfl
            · simp only [Matrix.sum_apply]
              refine Finset.sum_eq_zero fun W₁ _ => ?_
              split_ifs
              · simp [Matrix.smul_apply, diagReal_mul_matrix_mul_diagReal_apply, hφ0]
              · rfl
          have h2 : (if PX' (W ∩ X') = 0 then (0 : Matrix (Torus d L) (Torus d L) ℂ) else
              ∑ W₂, if W₂ ∩ X' = W ∩ X' then ((Φt.heavyLaw W₂ / PX' (W ∩ X') : ℝ) : ℂ) •
                (diagReal φ' * (projMatrix (Finset.univ \ (W₂ ∩ Y')) * Φt.dm W₂ *
                  projMatrix (Finset.univ \ (W₂ ∩ Y')) +
                  projMatrix (W₂ ∩ Y') * γ * projMatrix (W₂ ∩ Y')) * diagReal φ') else 0) x y = 0 := by
            split_ifs
            · rfl
            · simp only [Matrix.sum_apply]
              refine Finset.sum_eq_zero fun W₂ _ => ?_
              split_ifs with heq
              · have hxW2 : x ∈ W₂ := (Finset.mem_inter.mp (heq.symm ▸ Finset.mem_inter.mpr ⟨hxW, hxX'⟩)).1
                have hxB' : x ∉ W₂ ∩ Y' := fun h => hxY' (Finset.mem_inter.mp h).2
                simp [Matrix.smul_apply, diagReal_mul_matrix_mul_diagReal_apply, Matrix.add_apply,
                  projMatrix_mul_matrix_mul_projMatrix_apply, hxB', (Φt.dm_admissible W₂).2 hUinf x hxW2 y]
              · rfl
          rw [h1, h2, zero_add]
      · simp only [hWsub, ↓reduceIte]
        exact ⟨isOneParticleDM_zero, fun _ _ _ _ => rfl⟩ }

/-- Helper: compressing by `1_{Bᶜ}` drops `Tr(φ s(Γ) φ)` by at most `|B| log 2`. -/
private lemma opBinEnt_remove_B_trace_le {d L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (hEnt : MatrixEntropyInput d) (B : Finset (Torus d L)) (φ : Torus d L → ℝ)
    (hφ : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    {Γ : Matrix (Torus d L) (Torus d L) ℂ} (hΓ : IsOneParticleDM Γ) :
    ((diagReal φ * opBinEnt Γ * diagReal φ).trace).re - (B.card : ℝ) * Real.log 2 ≤
      ((diagReal φ * opBinEnt (projMatrix (Finset.univ \ B) * Γ * projMatrix (Finset.univ \ B)) *
        diagReal φ).trace).re := by
  let Bc := Finset.univ \ B
  have hcomp := hEnt.opBinEnt_compress L hL Bc Γ hΓ
  have hconj : (diagReal φ * (opBinEnt (projMatrix Bc * Γ * projMatrix Bc) -
      projMatrix Bc * opBinEnt Γ * projMatrix Bc) * (diagReal φ)ᴴ).PosSemidef :=
    hcomp.mul_mul_conjTranspose_same (diagReal φ)
  rw [diagReal_conjTranspose] at hconj
  have htr_nn : 0 ≤ ((diagReal φ * (opBinEnt (projMatrix Bc * Γ * projMatrix Bc) -
      projMatrix Bc * opBinEnt Γ * projMatrix Bc) * diagReal φ).trace).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    exact Finset.sum_nonneg fun x _ => posSemidef_diag_re_nonneg hconj x
  have htr_split : ((diagReal φ * (opBinEnt (projMatrix Bc * Γ * projMatrix Bc) -
      projMatrix Bc * opBinEnt Γ * projMatrix Bc) * diagReal φ).trace).re =
      ((diagReal φ * opBinEnt (projMatrix Bc * Γ * projMatrix Bc) * diagReal φ).trace).re -
      ∑ x ∈ Bc, (φ x) ^ 2 * (opBinEnt Γ x x).re := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    congr 1
    rw [diagReal_mul_trace_re, ← Finset.sum_subset (Finset.subset_univ Bc)]
    · refine Finset.sum_congr rfl fun x hx => by
        simp [projMatrix_mul_matrix_mul_projMatrix_apply, hx]
    · intro x _ hx; simp [projMatrix_mul_matrix_mul_projMatrix_apply, hx]
  have hdiff : ((diagReal φ * opBinEnt Γ * diagReal φ).trace).re -
      ∑ x ∈ Bc, (φ x) ^ 2 * (opBinEnt Γ x x).re =
      ∑ x ∈ B, (φ x) ^ 2 * (opBinEnt Γ x x).re := by
    rw [diagReal_mul_trace_re]
    have hBc_eq : Bc = Bᶜ := by ext x; simp [Bc]
    rw [hBc_eq, ← Finset.sum_add_sum_compl B (fun x => (φ x) ^ 2 * (opBinEnt Γ x x).re)]
    ring
  have hB_le : ∑ x ∈ B, (φ x) ^ 2 * (opBinEnt Γ x x).re ≤ (B.card : ℝ) * Real.log 2 := by
    calc ∑ x ∈ B, (φ x) ^ 2 * (opBinEnt Γ x x).re
        ≤ ∑ _x ∈ B, Real.log 2 := Finset.sum_le_sum fun x _ => by
          have hb := opBinEnt_diag_bounds hΓ x
          have hφ1 : (φ x) ^ 2 ≤ 1 := by nlinarith [(hφ x).1, (hφ x).2]
          nlinarith [sq_nonneg (φ x), hb.1, hb.2]
      _ = (B.card : ℝ) * Real.log 2 := by simp
  linarith

/-- Helper: `t`-average of localized electronic energy of a translated state. -/
private lemma elecEnergy_diagReal_avg_t_le {d L : ℕ} [NeZero L]
    (U : Repulsion) (μ : ℝ) (φ : Torus d L → ℝ) (Φ : State d L U) :
    let N : ℝ := ((L ^ d : ℕ) : ℝ)
    (∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
      elecEnergy U μ W₂ (diagReal φ * (translateState Φ t).dm W₂ * diagReal φ)) / N ≤
    ((∑ x : Torus d L, (φ x) ^ 2) / N) *
      (∑ W₀, Φ.heavyLaw W₀ * elecEnergy U μ W₀ (Φ.dm W₀)) +
    torusGradSq φ := by
  intro N
  have hN : 0 < N := torus_card_pos d L
  have hHop_le : ∀ (Γ' : Matrix (Torus d L) (Torus d L) ℂ), IsOneParticleDM Γ' →
      (hoppingMatrix d L * (diagReal φ * Γ' * diagReal φ)).trace.re ≤
        (1 / 2 : ℝ) * ∑ x : Torus d L, ∑ y : Torus d L,
          ((φ x) ^ 2 + (φ y) ^ 2) * (hoppingMatrix d L x y * Γ' y x).re +
        torusGradSq φ := by
    intro Γ' hΓ'
    have hdiff : (hoppingMatrix d L * (diagReal φ * Γ' * diagReal φ)).trace.re -
        (1 / 2 : ℝ) * ∑ x : Torus d L, ∑ y : Torus d L,
          ((φ x) ^ 2 + (φ y) ^ 2) * (hoppingMatrix d L x y * Γ' y x).re =
        (1 / 2 : ℝ) * ∑ x : Torus d L, ∑ y : Torus d L,
          if torusAdj x y then (φ x - φ y) ^ 2 * (Γ' y x).re else 0 := by
      rw [Matrix.trace, Complex.re_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [diagReal_mul_matrix_mul_diagReal_apply]
      by_cases hadj : torusAdj x y
      · have hre : (hoppingMatrix d L x y * ((φ y : ℂ) * Γ' y x * (φ x : ℂ))).re =
            -(φ y * φ x * (Γ' y x).re) := by
          simp only [hoppingMatrix, hadj, ↓reduceIte, neg_mul, one_mul, Complex.neg_re,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero]
          ring
        have hre2 : (hoppingMatrix d L x y * Γ' y x).re = -(Γ' y x).re := by
          simp [hoppingMatrix, hadj, Complex.neg_re]
        rw [hre, hre2, if_pos hadj]; ring
      · simp [hoppingMatrix, hadj]
    have hbd : (1 / 2 : ℝ) * ∑ x : Torus d L, ∑ y : Torus d L,
          (if torusAdj x y then (φ x - φ y) ^ 2 * (Γ' y x).re else 0) ≤ torusGradSq φ := by
      unfold torusGradSq
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_)
        (by norm_num)
      split_ifs
      · have h2 := posSemidef_two_mul_re_le hΓ'.1 y x one_pos
        have hdx := isOneParticleDM_diag_re_le_one hΓ' x
        have hdy := isOneParticleDM_diag_re_le_one hΓ' y
        simp only [one_mul, inv_one] at h2
        have hle1 : (Γ' y x).re ≤ 1 := by linarith
        nlinarith [sq_nonneg (φ x - φ y)]
      · exact le_rfl
    linarith
  let uOf (W : Finset (Torus d L)) (Γ : Matrix (Torus d L) (Torus d L) ℂ) : ℝ :=
    match U with | .finite u => u * ∑ x ∈ W, (φ x) ^ 2 * (Γ x x).re | .infinite => 0
  let uOf0 (W : Finset (Torus d L)) (Γ : Matrix (Torus d L) (Torus d L) ℂ) : ℝ :=
    match U with | .finite u => u * ∑ x ∈ W, (Γ x x).re | .infinite => 0
  have hPt : ∀ t W₂, elecEnergy U μ W₂ (diagReal φ * (translateState Φ t).dm W₂ * diagReal φ) ≤
      (1 / 2 : ℝ) * ∑ x : Torus d L, ∑ y : Torus d L,
        ((φ x) ^ 2 + (φ y) ^ 2) * (hoppingMatrix d L x y * (translateState Φ t).dm W₂ y x).re -
      μ * (∑ x : Torus d L, (φ x) ^ 2 * ((translateState Φ t).dm W₂ x x).re) +
      uOf W₂ ((translateState Φ t).dm W₂) + torusGradSq φ := by
    intro t W₂
    have hhop := hHop_le ((translateState Φ t).dm W₂) ((translateState Φ t).dm_admissible W₂).1
    cases U with
    | infinite =>
      unfold elecEnergy; dsimp only [uOf]
      rw [sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.smul_mul, one_mul,
        Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, diagReal_mul_trace_re]
      linarith
    | finite u =>
      unfold elecEnergy; dsimp only [uOf]
      rw [sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.smul_mul, one_mul,
        Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, diagReal_mul_trace_re]
      have hUeq : ∑ x ∈ W₂, ((diagReal φ * (translateState Φ t).dm W₂ * diagReal φ) x x).re =
          ∑ x ∈ W₂, (φ x) ^ 2 * ((translateState Φ t).dm W₂ x x).re :=
        Finset.sum_congr rfl fun x _ => by
          simp [diagReal_mul_matrix_mul_diagReal_apply, Complex.mul_re]; ring
      rw [hUeq]; linarith
  have hSumLe : ∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
        elecEnergy U μ W₂ (diagReal φ * (translateState Φ t).dm W₂ * diagReal φ) ≤
      ∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
        ((1 / 2 : ℝ) * ∑ x, ∑ y, ((φ x) ^ 2 + (φ y) ^ 2) *
            (hoppingMatrix d L x y * (translateState Φ t).dm W₂ y x).re -
          μ * (∑ x, (φ x) ^ 2 * ((translateState Φ t).dm W₂ x x).re) +
          uOf W₂ ((translateState Φ t).dm W₂) + torusGradSq φ) :=
    Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun W₂ _ =>
      mul_le_mul_of_nonneg_left (hPt t W₂) ((translateState Φ t).heavyLaw_nonneg W₂)
  have hW0_dm : ∀ W₀ (t : Torus d L), (translateState Φ t).dm (W₀.image (· + t)) =
      translateMatrix t (Φ.dm W₀) := fun W₀ t => by
    have h : (W₀.image (· + t)).image (· - t) = W₀ := by ext x; simp [sub_eq_add_neg]
    dsimp only [translateState]; rw [h]
  have hAvg_hop : ∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
        ((1 / 2 : ℝ) * ∑ x, ∑ y, ((φ x) ^ 2 + (φ y) ^ 2) *
          (hoppingMatrix d L x y * (translateState Φ t).dm W₂ y x).re) =
      (∑ x : Torus d L, (φ x) ^ 2) * (∑ W₀, Φ.heavyLaw W₀ * (hoppingMatrix d L * Φ.dm W₀).trace.re) := by
    rw [sum_translate_heavy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun W₀ _ => ?_
    rw [← mul_assoc, mul_comm (∑ x : Torus d L, (φ x) ^ 2), mul_assoc]
    congr 1
    simp_rw [hW0_dm W₀, ← Finset.mul_sum]
    have h1 : ∀ t : Torus d L, ∑ x : Torus d L, ∑ y : Torus d L,
          ((φ x) ^ 2 + (φ y) ^ 2) * (hoppingMatrix d L x y * translateMatrix t (Φ.dm W₀) y x).re =
        (∑ x, (φ x) ^ 2 * ∑ z, (hoppingMatrix d L (x - t) z * Φ.dm W₀ z (x - t)).re) +
        (∑ y, (φ y) ^ 2 * ∑ z, (hoppingMatrix d L z (y - t) * Φ.dm W₀ (y - t) z).re) := by
      intro t
      have hterm : ∀ x y : Torus d L, ((φ x) ^ 2 + (φ y) ^ 2) *
            (hoppingMatrix d L x y * translateMatrix t (Φ.dm W₀) y x).re =
          (φ x) ^ 2 * (hoppingMatrix d L (x - t) (y - t) * Φ.dm W₀ (y - t) (x - t)).re +
          (φ y) ^ 2 * (hoppingMatrix d L (x - t) (y - t) * Φ.dm W₀ (y - t) (x - t)).re := by
        intro x y
        have hhop : hoppingMatrix d L x y = hoppingMatrix d L (x - t) (y - t) := by
          simp only [hoppingMatrix, torusAdj_sub_iff]
        rw [hhop, translateMatrix]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun x _ => congrArg _
          (Equiv.sum_comp (Equiv.subRight t) (fun z => (hoppingMatrix d L (x - t) z * Φ.dm W₀ z (x - t)).re))
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => by
          rw [← Finset.mul_sum]
          exact congrArg _ (Equiv.sum_comp (Equiv.subRight t)
            (fun z => (hoppingMatrix d L z (y - t) * Φ.dm W₀ (y - t) z).re))
    simp_rw [h1, Finset.sum_add_distrib]
    rw [sum_translate_site (fun x => (φ x) ^ 2) (fun u => ∑ z, (hoppingMatrix d L u z * Φ.dm W₀ z u).re),
      sum_translate_site (fun y => (φ y) ^ 2) (fun u => ∑ z, (hoppingMatrix d L z u * Φ.dm W₀ u z).re)]
    have hTr1 : ∑ u : Torus d L, ∑ z : Torus d L, (hoppingMatrix d L u z * Φ.dm W₀ z u).re =
        (hoppingMatrix d L * Φ.dm W₀).trace.re := by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    have hTr2 : ∑ u : Torus d L, ∑ z : Torus d L, (hoppingMatrix d L z u * Φ.dm W₀ u z).re =
        (hoppingMatrix d L * Φ.dm W₀).trace.re := by
      rw [Finset.sum_comm]
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    rw [hTr1, hTr2]; ring
  have hAvg_mu : ∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
        (μ * ∑ x : Torus d L, (φ x) ^ 2 * ((translateState Φ t).dm W₂ x x).re) =
      (∑ x : Torus d L, (φ x) ^ 2) * (∑ W₀, Φ.heavyLaw W₀ * (μ * (Φ.dm W₀).trace.re)) := by
    rw [sum_translate_heavy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun W₀ _ => ?_
    rw [← mul_assoc, mul_comm (∑ x : Torus d L, (φ x) ^ 2), mul_assoc]
    congr 1
    simp_rw [hW0_dm W₀, ← Finset.mul_sum]
    have hts : ∑ t : Torus d L, ∑ x : Torus d L, (φ x) ^ 2 * (translateMatrix t (Φ.dm W₀) x x).re =
        (∑ x : Torus d L, (φ x) ^ 2) * ∑ y : Torus d L, (Φ.dm W₀ y y).re :=
      sum_translate_site (fun x => (φ x) ^ 2) (fun y => (Φ.dm W₀ y y).re)
    rw [hts]
    have hTr : ∑ y : Torus d L, (Φ.dm W₀ y y).re = (Φ.dm W₀).trace.re := by
      simp [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    rw [hTr]; ring
  have hAvg_U : ∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
        uOf W₂ ((translateState Φ t).dm W₂) =
      (∑ x : Torus d L, (φ x) ^ 2) * (∑ W₀, Φ.heavyLaw W₀ * uOf0 W₀ (Φ.dm W₀)) := by
    cases U with
    | infinite => simp [uOf, uOf0]
    | finite u =>
      dsimp only [uOf, uOf0]
      rw [sum_translate_heavy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun W₀ _ => ?_
      rw [← mul_assoc, mul_comm (∑ x : Torus d L, (φ x) ^ 2), mul_assoc]
      congr 1
      simp_rw [hW0_dm W₀, ← Finset.mul_sum]
      have hSite : ∀ t, ∑ x ∈ W₀.image (· + t), (φ x) ^ 2 * (translateMatrix t (Φ.dm W₀) x x).re =
          ∑ x : Torus d L, (φ x) ^ 2 * (if x - t ∈ W₀ then (Φ.dm W₀ (x - t) (x - t)).re else 0) := by
        intro t
        rw [← Finset.sum_subset (Finset.subset_univ (W₀.image (· + t)))]
        · refine Finset.sum_congr rfl fun x hx => ?_
          have hxm : x - t ∈ W₀ := by rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩; simpa using hy
          simp [hxm, translateMatrix]
        · intro x _ hx
          have hxm : x - t ∉ W₀ := fun h => hx (Finset.mem_image.mpr ⟨x - t, h, sub_add_cancel x t⟩)
          simp [hxm]
      have hts : ∑ t : Torus d L, ∑ x ∈ W₀.image (· + t), (φ x) ^ 2 * (translateMatrix t (Φ.dm W₀) x x).re =
          (∑ x : Torus d L, (φ x) ^ 2) * ∑ y : Torus d L, (if y ∈ W₀ then (Φ.dm W₀ y y).re else 0) := by
        simp_rw [hSite]
        exact sum_translate_site (fun x => (φ x) ^ 2) (fun y => if y ∈ W₀ then (Φ.dm W₀ y y).re else 0)
      rw [hts]
      have h2 : ∑ y : Torus d L, (if y ∈ W₀ then (Φ.dm W₀ y y).re else 0) =
          ∑ y ∈ W₀, (Φ.dm W₀ y y).re := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h2]; ring
  have hAvg_grad : ∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ * torusGradSq φ =
      N * torusGradSq φ := by
    have h1 : ∀ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ * torusGradSq φ = torusGradSq φ :=
      fun t => by rw [← Finset.sum_mul, (translateState Φ t).heavyLaw_sum, one_mul]
    simp_rw [h1, Finset.sum_const, card_univ_torus, nsmul_eq_mul]
    rfl
  have hRhs : ∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
        ((1 / 2 : ℝ) * ∑ x, ∑ y, ((φ x) ^ 2 + (φ y) ^ 2) *
            (hoppingMatrix d L x y * (translateState Φ t).dm W₂ y x).re -
          μ * (∑ x, (φ x) ^ 2 * ((translateState Φ t).dm W₂ x x).re) +
          uOf W₂ ((translateState Φ t).dm W₂) + torusGradSq φ) =
      (∑ x : Torus d L, (φ x) ^ 2) * (∑ W₀, Φ.heavyLaw W₀ * elecEnergy U μ W₀ (Φ.dm W₀)) +
      N * torusGradSq φ := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hAvg_hop, hAvg_mu, hAvg_U, hAvg_grad]
    congr 1
    have hElec0 : ∀ W₀, elecEnergy U μ W₀ (Φ.dm W₀) =
        (hoppingMatrix d L * Φ.dm W₀).trace.re - μ * (Φ.dm W₀).trace.re + uOf0 W₀ (Φ.dm W₀) := by
      intro W₀
      unfold elecEnergy
      rw [sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.smul_mul, one_mul,
        Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      cases U <;> rfl
    simp_rw [hElec0, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hdiv := div_le_div_of_nonneg_right (hSumLe.trans_eq hRhs) hN.le
  rw [add_div, mul_div_right_comm, mul_div_cancel_left₀ _ hN.ne'] at hdiv
  exact hdiv

set_option maxHeartbeats 2000000 in
/-- Per-shift `t`-average free energy upper bound for `gluedStateE`. -/
private lemma freeEnergyFunc_gluedStateE_avg_t_le {d L s w : ℕ} [NeZero L] [NeZero (L / s)]
    (hd : 2 ≤ d) (hL : 3 ≤ L) (hs : 1 ≤ s) (hdiv : s ∣ L) (h3s : 3 * s ≤ L)
    (hw : 1 ≤ w) (h8w : 8 * w ≤ s)
    (hEnt : MatrixEntropyInput d) {U : Repulsion} (hU16 : U.ge (16 * (d : ℝ)))
    {T μ μL η b c_star : ℝ} (hT : 0 < T) (hTη : T ≤ η / 8) (hμ : μ ∈ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ)))
    (hμL : |μL - freePressureZero d μ| ≤ η) (hc_pos : 0 < c_star) (hb : 0 < b) (hη : 0 < η)
    (Ocubes : Finset (Torus d (L / s))) (τ : Torus d L)
    (hU : (unionCubes L s Ocubes).image (· + τ) ≠ Finset.univ)
    (f Φ : State d L U)
    (hΦ_g : heavyDensityFinite Φ ≤ 4 * b)
    (hΦ_bdry : (∑ W : Finset (Torus d L), Φ.heavyLaw W * (bdryCard W : ℝ)) ≤
      (6 / c_star) * η * ((L ^ d : ℕ) : ℝ)) :
    let O := unionCubes L s Ocubes
    let Oτ := O.image (· + τ)
    let QO := boundaryCubes Ocubes
    let nO : ℝ := (QO.card : ℝ)
    let φ := gasPhi O w τ
    let φ' := gasPhiPrime O w τ
    let ψ := gasCutoff O w τ
    let N : ℝ := ((L ^ d : ℕ) : ℝ)
    let εL : ℝ := max 0 (freePressureZero d μ - freePressureL d L T μ)
    let Y : Finset (Torus d L) :=
      Finset.univ.filter fun x => w < distToComp Oτ x ∧ distToComp Oτ x < 2 * w
    (∑ t : Torus d L, freeEnergyFunc d L U T μ μL
        (gluedStateE O w hw T μ hT hL τ hU f Φ t)) / N ≤
      localFe d L U T μ μL φ f +
      ((∑ x : Torus d L, (φ' x) ^ 2) / N) * freeEnergyFunc d L U T μ μL Φ -
      freePressureL d L T μ * (∑ x : Torus d L, (ψ x) ^ 2) +
      (128 * (d : ℝ) ^ 2 / (w : ℝ) + 48 * (d : ℝ) ^ 2 * b +
        (8 * (d : ℝ) + 24 * (d : ℝ) / c_star) * (w : ℝ) * η) *
        ((s ^ (d - 1) : ℕ) : ℝ) * nO +
      2 * εL * N +
      2 * ∑ W : Finset (Torus d L), f.heavyLaw W *
        ((((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
            p.1 ∉ W ∧ p.2 ∈ W ∩ Y ∧ torusAdj p.1 p.2).card : ℝ) +
          2 * (d : ℝ) * (((W.filter fun x => distToComp Oτ x = 2 * w).card : ℝ) +
            ((W.filter fun x => distToComp Oτ x = w).card : ℝ))) := by
  intro O Oτ QO nO φ φ' ψ N εL Y
  have hN : 0 < N := torus_card_pos d L
  let X : Finset (Torus d L) := Finset.univ.filter fun x => 2 * w ≤ distToComp Oτ x
  let X' : Finset (Torus d L) := Finset.univ.filter fun x => distToComp Oτ x = 0
  let Y' : Finset (Torus d L) := Finset.univ.filter fun x => 0 < distToComp Oτ x ∧ distToComp Oτ x < w
  let γ := freeGasDM d L T μ
  have hγDM : IsOneParticleDM γ := (freeGasDM_diag_identity hL T hT μ).1
  have hdisj : Disjoint X X' := by
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [X, X', Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'; omega
  have hdisj_XY : Disjoint X Y := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [X, Y, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
  have hdisj_X'Y' : Disjoint X' Y' := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [X', Y', Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
  have hdisj_YY' : Disjoint Y Y' := by
    rw [Finset.disjoint_left]; intro x hy hy'
    simp only [Y, Y', Finset.mem_filter, Finset.mem_univ, true_and] at hy hy'; omega
  have hφ_Icc : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1 := fun x => (gasCutoffs_props O w hw τ x).1
  have hφ'_Icc : ∀ x, φ' x ∈ Set.Icc (0 : ℝ) 1 := fun x => (gasCutoffs_props O w hw τ x).2.1
  have hψ_Icc : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1 := fun x => (gasCutoffs_props O w hw τ x).2.2.1
  have hμ_pL : μL - freePressureL d L T μ ≤ η + εL := by
    have h1 : μL - freePressureZero d μ ≤ η := (abs_le.mp hμL).2
    have h2 : freePressureZero d μ - freePressureL d L T μ ≤ εL := le_max_right _ _
    linarith
  have hεL_nn : 0 ≤ εL := le_max_left _ _
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  -- Support identities for φ and φ'
  have hsupp_φ : (Finset.univ.filter fun x => φ x ≠ 0) = X ∪ Y := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, X, Y, φ, Oτ, O,
      gasPhi_ne_zero_iff hw hU]
    omega
  have hsupp_φ' : (Finset.univ.filter fun x => φ' x ≠ 0) = X' ∪ Y' := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, X', Y', φ', Oτ, O,
      gasPhiPrime_ne_zero_iff hw hU]
    omega
  -- Shannon entropy subadditivity for f: S(P_{supp φ}) ≤ S(P_X) + |Y| log 2
  have hShan_f : shannonEnt (marginalLaw f.heavyLaw (Finset.univ.filter fun x => φ x ≠ 0)) ≤
      shannonEnt (marginalLaw f.heavyLaw X) + (Y.card : ℝ) * Real.log 2 := by
    let suppPhi := Finset.univ.filter fun x => φ x ≠ 0
    have hP0 : ∀ W, 0 ≤ marginalLaw f.heavyLaw suppPhi W :=
      marginalLaw_nonneg f.heavyLaw f.heavyLaw_nonneg suppPhi
    have hP1 : ∑ W, marginalLaw f.heavyLaw suppPhi W = 1 :=
      marginalLaw_sum f.heavyLaw f.heavyLaw_sum suppPhi
    let cov : Fin 2 → Finset (Torus d L) := ![X ∪ (Finset.univ \ suppPhi), Y]
    have hcov : ∀ x : Torus d L, ∃ i : Fin 2, x ∈ cov i := by
      intro x
      by_cases hx : x ∈ suppPhi
      · have hx' : x ∈ X ∪ Y := hsupp_φ ▸ hx
        rcases Finset.mem_union.mp hx' with hX | hY
        · exact ⟨0, Finset.mem_union_left _ hX⟩
        · exact ⟨1, hY⟩
      · exact ⟨0, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)⟩
    have hsub := shannonEnt_subadd_cover (marginalLaw f.heavyLaw suppPhi) hP0 hP1 cov hcov
    rw [Fin.sum_univ_two] at hsub
    simp only [cov, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      marginalLaw_marginalLaw] at hsub
    have hI0 : suppPhi ∩ (X ∪ (Finset.univ \ suppPhi)) = X := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
        true_and, suppPhi, hsupp_φ]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact h2
        · exact absurd h1 h2
      · intro hX; exact ⟨Or.inl hX, Or.inl hX⟩
    have hI1 : suppPhi ∩ Y = Y := by
      dsimp only [suppPhi]; rw [hsupp_φ]; exact Finset.inter_eq_right.mpr Finset.subset_union_right
    rw [hI0, hI1] at hsub
    have hYbd := (shannonEnt_bounds f.heavyLaw f.heavyLaw_nonneg f.heavyLaw_sum Y).2
    linarith
  -- Layer gas bound via lemma_2_3 with B = univ
  have hLayer_gas : ((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) *
        (diagReal ψ * γ * diagReal ψ)).trace.re -
      T * ((diagReal ψ * opBinEnt γ * diagReal ψ).trace).re ≤
      -freePressureL d L T μ * (∑ x : Torus d L, (ψ x) ^ 2) + torusGradSq ψ := by
    have h23 := lemma_2_3 d hd hEnt L hL T hT μ Finset.univ ψ hψ_Icc
    simp only [projMatrix_univ, one_mul, mul_one, Finset.mem_univ, not_true_eq_false, false_and,
      ↓reduceIte, Finset.sum_const_zero, add_zero] at h23
    exact h23
  -- Helper: bound for removing B = W ∩ Z from a state with cutoff χ
  have hRemovePair : ∀ (Z : Finset (Torus d L)) (χ : Torus d L → ℝ)
      (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
      (W W_new : Finset (Torus d L))
      (hWnew : ∀ x, χ x ≠ 0 → (x ∈ W_new ↔ x ∈ W ∧ x ∉ W ∩ Z))
      (hDisjWZ : Disjoint W_new (W ∩ Z))
      (Γ : Matrix (Torus d L) (Torus d L) ℂ) (hΓ : AdmissibleDM U W Γ),
      let B := W ∩ Z
      let Bc := Finset.univ \ B
      (elecEnergy U μ W_new (diagReal χ * (projMatrix Bc * Γ * projMatrix Bc) * diagReal χ) -
        T * ((diagReal χ * opBinEnt (projMatrix Bc * Γ * projMatrix Bc) * diagReal χ).trace).re) +
      (elecEnergy U μ W_new (diagReal χ * (projMatrix B * γ * projMatrix B) * diagReal χ) -
        T * ((diagReal χ * opBinEnt (projMatrix B * γ * projMatrix B) * diagReal χ).trace).re) ≤
      elecEnergy U μ W (diagReal χ * Γ * diagReal χ) -
        T * ((diagReal χ * opBinEnt Γ * diagReal χ).trace).re -
        freePressureL d L T μ * (∑ x ∈ B, (χ x) ^ 2) +
        torusGradSq χ + T * Real.log 2 * (Z.card : ℝ) +
        2 * (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
          p.1 ∈ B ∧ p.2 ∉ B ∧ torusAdj p.1 p.2).card : ℝ) := by
    intro Z χ hχ W W_new hWnew hDisjWZ Γ hΓ B Bc
    have hrem := elecEnergy_remove_B_le U hU16 μ hμ.2 χ hχ W B W_new Finset.inter_subset_left hWnew Γ hΓ
    have hrem_bd : elecEnergy U μ W_new (diagReal χ * (projMatrix Bc * Γ * projMatrix Bc) * diagReal χ) -
        elecEnergy U μ W (diagReal χ * Γ * diagReal χ) ≤
        (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
          p.1 ∈ B ∧ p.2 ∉ B ∧ torusAdj p.1 p.2).card : ℝ) := by
      cases U with
      | infinite =>
        have : 0 ≤ (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
            p.1 ∈ B ∧ p.2 ∉ B ∧ torusAdj p.1 p.2).card : ℝ) := Nat.cast_nonneg _
        linarith
      | finite u =>
        have hu16 : 16 * (d : ℝ) ≤ u := hU16
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        have hu_pos : 0 < u := by linarith
        have hcoef : 8 * (d : ℝ) / u ≤ 1 := by rw [div_le_one hu_pos]; linarith
        have hsub_card : ((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
              p.1 ∈ B ∧ p.2 ∉ B ∧ torusAdj p.1 p.2 ∧ χ p.2 ≠ 0).card ≤
            ((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
              p.1 ∈ B ∧ p.2 ∉ B ∧ torusAdj p.1 p.2).card :=
          Finset.card_le_card fun p hp => by
            rcases Finset.mem_filter.mp hp with ⟨hmem, h1, h2, h3, _⟩
            exact Finset.mem_filter.mpr ⟨hmem, h1, h2, h3⟩
        have hsub_r : (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
              p.1 ∈ B ∧ p.2 ∉ B ∧ torusAdj p.1 p.2 ∧ χ p.2 ≠ 0).card : ℝ) ≤
            (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
              p.1 ∈ B ∧ p.2 ∉ B ∧ torusAdj p.1 p.2).card : ℝ) := by exact_mod_cast hsub_card
        have hmul := mul_le_mul hcoef hsub_r (Nat.cast_nonneg _) zero_le_one
        linarith
    have hent := opBinEnt_remove_B_trace_le hL hEnt B χ hχ hΓ.1
    have hB_le_Z : (B.card : ℝ) ≤ (Z.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have hgas_U0 : elecEnergy U μ W_new (diagReal χ * (projMatrix B * γ * projMatrix B) * diagReal χ) =
        ((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) *
          (diagReal χ * (projMatrix B * γ * projMatrix B) * diagReal χ)).trace.re := by
      cases U with
      | infinite => simp [elecEnergy]
      | finite u =>
        unfold elecEnergy; dsimp only
        have h0 : ∑ x ∈ W_new, ((diagReal χ * (projMatrix B * γ * projMatrix B) * diagReal χ) x x).re = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hxB : x ∉ B := Finset.disjoint_left.mp hDisjWZ hx
          simp [diagReal_mul_matrix_mul_diagReal_apply, projMatrix_mul_matrix_mul_projMatrix_apply, hxB]
        rw [h0, mul_zero, add_zero]
    have h23 := lemma_2_3 d hd hEnt L hL T hT μ B χ hχ
    have hbdry_le : (∑ x ∈ B, ∑ y : Torus d L, if y ∉ B ∧ torusAdj x y then (χ x) ^ 2 else 0) ≤
        (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
          p.1 ∈ B ∧ p.2 ∉ B ∧ torusAdj p.1 p.2).card : ℝ) := by
      calc ∑ x ∈ B, ∑ y : Torus d L, (if y ∉ B ∧ torusAdj x y then (χ x) ^ 2 else 0)
          ≤ ∑ x ∈ B, ∑ y : Torus d L, (if y ∉ B ∧ torusAdj x y then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
              by_cases h : y ∉ B ∧ torusAdj x y
              · rw [if_pos h, if_pos h]
                obtain ⟨h1, h2⟩ := Set.mem_Icc.mp (hχ x)
                nlinarith
              · rw [if_neg h, if_neg h]
        _ = ∑ x : Torus d L, ∑ y : Torus d L, if x ∈ B ∧ y ∉ B ∧ torusAdj x y then (1 : ℝ) else 0 := by
            rw [← Finset.sum_subset (Finset.subset_univ B)]
            · refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y _ => by simp [hx]
            · intro x _ hx; simp [hx]
        _ = _ := by
            rw [← Finset.sum_product', Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 2
    have hT_ent : -T * ((diagReal χ * opBinEnt (projMatrix Bc * Γ * projMatrix Bc) * diagReal χ).trace).re ≤
        -T * ((diagReal χ * opBinEnt Γ * diagReal χ).trace).re + T * Real.log 2 * (Z.card : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hent hT.le, mul_le_mul_of_nonneg_left hB_le_Z (mul_nonneg hT.le hlog2_nn)]
    rw [hgas_U0]
    linarith
  -- Boundary pair splitting: {(x ∈ W ∩ Z, y ∉ W ∩ Z, x ~ y)} into (y ∉ W) and (y ∈ W, y ∉ Z)
  have hPair_split : ∀ (W Z : Finset (Torus d L)),
      (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
          p.1 ∈ W ∩ Z ∧ p.2 ∉ W ∩ Z ∧ torusAdj p.1 p.2).card : ℝ) ≤
      (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
          p.1 ∉ W ∧ p.2 ∈ W ∩ Z ∧ torusAdj p.1 p.2).card : ℝ) +
      (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
          p.1 ∈ Z ∧ p.2 ∈ W ∧ p.2 ∉ Z ∧ torusAdj p.1 p.2).card : ℝ) := by
    intro W Z
    let A0 := (Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
      p.1 ∈ W ∩ Z ∧ p.2 ∉ W ∩ Z ∧ torusAdj p.1 p.2
    let A1 := (Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
      p.1 ∈ W ∩ Z ∧ p.2 ∉ W ∧ torusAdj p.1 p.2
    let A2 := (Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
      p.1 ∈ Z ∧ p.2 ∈ W ∧ p.2 ∉ Z ∧ torusAdj p.1 p.2
    have hsub : A0 ⊆ A1 ∪ A2 := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hmem, h1, h2, hadj⟩
      by_cases hp2 : p.2 ∈ W
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, (Finset.mem_inter.mp h1).2,
          hp2, fun hZ => h2 (Finset.mem_inter.mpr ⟨hp2, hZ⟩), hadj⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, h1, hp2, hadj⟩)
    have hA1_eq : A1.card = ((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
        p.1 ∉ W ∧ p.2 ∈ W ∩ Z ∧ torusAdj p.1 p.2).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_, h1, h2, hadj⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          h2, h1, torusAdj_symm hadj⟩
      · intro p₁ _ p₂ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_, h1, h2, hadj⟩
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          h2, h1, torusAdj_symm hadj⟩, rfl⟩
    have hcard : A0.card ≤ A1.card + A2.card := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [hA1_eq] at hcard
    exact_mod_cast hcard
  -- For Y: p.1 ∈ Y ∧ p.2 ∈ W ∧ p.2 ∉ Y ∧ torusAdj p.1 p.2 implies p.2 ∈ W ∧ (v(p.2) = 2w ∨ v(p.2) = w)
  have hPair_Y : ∀ W : Finset (Torus d L),
      (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
          p.1 ∈ Y ∧ p.2 ∈ W ∧ p.2 ∉ Y ∧ torusAdj p.1 p.2).card : ℝ) ≤
      2 * (d : ℝ) * (((W.filter fun x => distToComp Oτ x = 2 * w).card : ℝ) +
        ((W.filter fun x => distToComp Oτ x = w).card : ℝ)) := by
    intro W
    let W2w := W.filter fun x => distToComp Oτ x = 2 * w
    let Ww := W.filter fun x => distToComp Oτ x = w
    have hcard : ((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
          p.1 ∈ Y ∧ p.2 ∈ W ∧ p.2 ∉ Y ∧ torusAdj p.1 p.2).card ≤
        2 * d * (W2w.card + Ww.card) := by
      let Cover := (W2w ∪ Ww).biUnion fun y =>
        (Finset.univ.filter fun x => torusAdj y x).image fun x => (x, y)
      have hsub : ((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
          p.1 ∈ Y ∧ p.2 ∈ W ∧ p.2 ∉ Y ∧ torusAdj p.1 p.2) ⊆ Cover := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_, hp1Y, hp2W, hp2nY, hadj⟩
        simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hp1Y hp2nY
        have h1 := distToComp_adj_le Oτ hadj
        have h2 := distToComp_adj_le Oτ (torusAdj_symm hadj)
        have hmem : p.2 ∈ W2w ∪ Ww := by
          simp only [W2w, Ww, Finset.mem_union, Finset.mem_filter, hp2W, true_and]
          omega
        exact Finset.mem_biUnion.mpr ⟨p.2, hmem, Finset.mem_image.mpr
          ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, torusAdj_symm hadj⟩, rfl⟩⟩
      calc _ ≤ Cover.card := Finset.card_le_card hsub
        _ ≤ ∑ y ∈ W2w ∪ Ww, ((Finset.univ.filter fun x => torusAdj y x).image fun x => (x, y)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ W2w ∪ Ww, (2 * d) := Finset.sum_le_sum fun y _ =>
            Finset.card_image_le.trans (card_torusAdj_le y)
        _ = (W2w ∪ Ww).card * (2 * d) := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ (W2w.card + Ww.card) * (2 * d) := Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
        _ = 2 * d * (W2w.card + Ww.card) := Nat.mul_comm _ _
    have hcast : (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
          p.1 ∈ Y ∧ p.2 ∈ W ∧ p.2 ∉ Y ∧ torusAdj p.1 p.2).card : ℝ) ≤
        ((2 * d * (W2w.card + Ww.card) : ℕ) : ℝ) := by exact_mod_cast hcard
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hcast
    exact hcast
  -- Step 1: Per-t upper bound on freeEnergyFunc (gluedStateE ... t)
  have hper_t : ∀ t : Torus d L,
      let Φt := translateState Φ t
      freeEnergyFunc d L U T μ μL (gluedStateE O w hw T μ hT hL τ hU f Φ t) ≤
        localFe d L U T μ μL φ f +
        (∑ W₂, Φt.heavyLaw W₂ *
          (elecEnergy U μ W₂ (diagReal φ' * Φt.dm W₂ * diagReal φ') -
            T * ((diagReal φ' * opBinEnt (Φt.dm W₂) * diagReal φ').trace).re -
            μL * ∑ x ∈ W₂, (φ' x) ^ 2)) -
        T * shannonEnt (marginalLaw Φt.heavyLaw X') -
        freePressureL d L T μ * (∑ x : Torus d L, (ψ x) ^ 2) +
        (torusGradSq φ + torusGradSq ψ + torusGradSq φ') +
        (2 * T * Real.log 2 + η) * (Y.card : ℝ) + (T * Real.log 2 + η) * (Y'.card : ℝ) +
        2 * εL * N +
        2 * ∑ W₁, f.heavyLaw W₁ *
          ((((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
              p.1 ∉ W₁ ∧ p.2 ∈ W₁ ∩ Y ∧ torusAdj p.1 p.2).card : ℝ) +
            2 * (d : ℝ) * (((W₁.filter fun x => distToComp Oτ x = 2 * w).card : ℝ) +
              ((W₁.filter fun x => distToComp Oτ x = w).card : ℝ))) +
        2 * ∑ W₂, Φt.heavyLaw W₂ *
          ((((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
              p.1 ∉ W₂ ∧ p.2 ∈ W₂ ∩ Y' ∧ torusAdj p.1 p.2).card : ℝ) +
            (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
              p.1 ∈ Y' ∧ p.2 ∈ W₂ ∧ p.2 ∉ Y' ∧ torusAdj p.1 p.2).card : ℝ)) := by
    intro t Φt
    let Ξ := gluedStateE O w hw T μ hT hL τ hU f Φ t
    let PX := marginalLaw f.heavyLaw X
    let PX' := marginalLaw Φt.heavyLaw X'
    have hPX_sum : ∑ S₁, PX S₁ = 1 := marginalLaw_sum f.heavyLaw f.heavyLaw_sum X
    have hPX'_sum : ∑ S₂, PX' S₂ = 1 := marginalLaw_sum Φt.heavyLaw Φt.heavyLaw_sum X'
    have hU1 : ∑ S₁ ∈ X.powerset, PX S₁ = 1 := by
      rw [← hPX_sum]
      exact Finset.sum_subset (Finset.subset_univ _) fun S₁ _ hS₁ =>
        marginalLaw_eq_zero_of_not_subset _ _ _ (Finset.mem_powerset.not.mp hS₁)
    have hV1 : ∑ S₂ ∈ X'.powerset, PX' S₂ = 1 := by
      rw [← hPX'_sum]
      exact Finset.sum_subset (Finset.subset_univ _) fun S₂ _ hS₂ =>
        marginalLaw_eq_zero_of_not_subset _ _ _ (Finset.mem_powerset.not.mp hS₂)
    have hInter : ∀ S₁ ∈ X.powerset, ∀ S₂ ∈ X'.powerset, (S₁ ∪ S₂) ∩ X = S₁ ∧ (S₁ ∪ S₂) ∩ X' = S₂ := by
      intro S₁ hS₁ S₂ hS₂
      simp only [Finset.mem_powerset] at hS₁ hS₂
      exact ⟨by rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hS₁,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_right hS₂).symm, Finset.union_empty],
        by rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hS₁),
          Finset.inter_eq_left.mpr hS₂, Finset.empty_union]⟩
    have hShan : shannonEnt Ξ.heavyLaw = shannonEnt PX + shannonEnt PX' :=
      (shannonEnt_product_disjoint hdisj PX PX'
        (marginalLaw_eq_zero_of_not_subset f.heavyLaw X)
        (marginalLaw_eq_zero_of_not_subset Φt.heavyLaw X') hPX_sum hPX'_sum).2
    -- Per-W entropy lower bound via opBinEnt_trace_jensen_fintype
    have hEntW : ∀ W : Finset (Torus d L), Ξ.heavyLaw W ≠ 0 →
        (∑ W₁, if W₁ ∩ X = W ∩ X then (f.heavyLaw W₁ / PX (W ∩ X)) *
          (((diagReal φ * opBinEnt (projMatrix (Finset.univ \ (W₁ ∩ Y)) * f.dm W₁ *
              projMatrix (Finset.univ \ (W₁ ∩ Y))) * diagReal φ).trace).re +
            ((diagReal φ * opBinEnt (projMatrix (W₁ ∩ Y) * γ * projMatrix (W₁ ∩ Y)) * diagReal φ).trace).re) else 0) +
        ((diagReal ψ * opBinEnt γ * diagReal ψ).trace).re +
        (∑ W₂, if W₂ ∩ X' = W ∩ X' then (Φt.heavyLaw W₂ / PX' (W ∩ X')) *
          (((diagReal φ' * opBinEnt (projMatrix (Finset.univ \ (W₂ ∩ Y')) * Φt.dm W₂ *
              projMatrix (Finset.univ \ (W₂ ∩ Y'))) * diagReal φ').trace).re +
            ((diagReal φ' * opBinEnt (projMatrix (W₂ ∩ Y') * γ * projMatrix (W₂ ∩ Y')) * diagReal φ').trace).re) else 0) ≤
        trBinEnt (Ξ.dm W) := by
      intro W hWne
      have hWsub : W ⊆ X ∪ X' := by
        by_contra hnot
        apply hWne
        change (if W ⊆ X ∪ X' then PX (W ∩ X) * PX' (W ∩ X') else 0) = 0
        rw [if_neg hnot]
      have hPmul : Ξ.heavyLaw W = PX (W ∩ X) * PX' (W ∩ X') := by
        change (if W ⊆ X ∪ X' then PX (W ∩ X) * PX' (W ∩ X') else 0) = _
        rw [if_pos hWsub]
      rw [hPmul] at hWne
      have hPX_ne : PX (W ∩ X) ≠ 0 := left_ne_zero_of_mul hWne
      have hPX'_ne : PX' (W ∩ X') ≠ 0 := right_ne_zero_of_mul hWne
      have hPX_pos : 0 < PX (W ∩ X) :=
        lt_of_le_of_ne (marginalLaw_nonneg f.heavyLaw f.heavyLaw_nonneg X _) (Ne.symm hPX_ne)
      have hPX'_pos : 0 < PX' (W ∩ X') :=
        lt_of_le_of_ne (marginalLaw_nonneg Φt.heavyLaw Φt.heavyLaw_nonneg X' _) (Ne.symm hPX'_ne)
      let α : Finset (Torus d L) → ℝ := fun W₁ => if W₁ ∩ X = W ∩ X then f.heavyLaw W₁ / PX (W ∩ X) else 0
      let β : Finset (Torus d L) → ℝ := fun W₂ => if W₂ ∩ X' = W ∩ X' then Φt.heavyLaw W₂ / PX' (W ∩ X') else 0
      have hα0 : ∀ W₁, 0 ≤ α W₁ := fun W₁ => by
        by_cases h : W₁ ∩ X = W ∩ X
        · simp only [α, h, ↓reduceIte]; exact div_nonneg (f.heavyLaw_nonneg W₁) hPX_pos.le
        · simp [α, h]
      have hβ0 : ∀ W₂, 0 ≤ β W₂ := fun W₂ => by
        by_cases h : W₂ ∩ X' = W ∩ X'
        · simp only [β, h, ↓reduceIte]; exact div_nonneg (Φt.heavyLaw_nonneg W₂) hPX'_pos.le
        · simp [β, h]
      have hα1 : ∑ W₁, α W₁ = 1 := by
        have : ∑ W₁, α W₁ = (∑ W₁, if W₁ ∩ X = W ∩ X then f.heavyLaw W₁ else 0) / PX (W ∩ X) := by
          simp only [α, Finset.sum_div]; refine Finset.sum_congr rfl fun W₁ _ => by split_ifs <;> simp
        rw [this]; exact div_self hPX_ne
      have hβ1 : ∑ W₂, β W₂ = 1 := by
        have : ∑ W₂, β W₂ = (∑ W₂, if W₂ ∩ X' = W ∩ X' then Φt.heavyLaw W₂ else 0) / PX' (W ∩ X') := by
          simp only [β, Finset.sum_div]; refine Finset.sum_congr rfl fun W₂ _ => by split_ifs <;> simp
        rw [this]; exact div_self hPX'_ne
      let ι := (Finset (Torus d L) × Bool) ⊕ Unit ⊕ (Finset (Torus d L) × Bool)
      let φI : ι → Torus d L → ℝ :=
        Sum.elim
          (fun p x => if p.2 then (if x ∈ p.1 ∩ Y then Real.sqrt (α p.1) * φ x else 0)
            else (if x ∉ p.1 ∩ Y then Real.sqrt (α p.1) * φ x else 0))
          (Sum.elim (fun _ x => ψ x)
            (fun p x => if p.2 then (if x ∈ p.1 ∩ Y' then Real.sqrt (β p.1) * φ' x else 0)
              else (if x ∉ p.1 ∩ Y' then Real.sqrt (β p.1) * φ' x else 0)))
      let ΓI : ι → Matrix (Torus d L) (Torus d L) ℂ :=
        Sum.elim
          (fun p => if p.2 then projMatrix (p.1 ∩ Y) * γ * projMatrix (p.1 ∩ Y)
            else projMatrix (Finset.univ \ (p.1 ∩ Y)) * f.dm p.1 * projMatrix (Finset.univ \ (p.1 ∩ Y)))
          (Sum.elim (fun _ => γ)
            (fun p => if p.2 then projMatrix (p.1 ∩ Y') * γ * projMatrix (p.1 ∩ Y')
              else projMatrix (Finset.univ \ (p.1 ∩ Y')) * Φt.dm p.1 * projMatrix (Finset.univ \ (p.1 ∩ Y'))))
      have hsum1 : ∀ x : Torus d L, ∑ i : ι, (φI i x) ^ 2 = 1 := by
        intro x
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
        have h1 : ∑ W₁, ∑ b : Bool, (φI (Sum.inl (W₁, b)) x) ^ 2 = (φ x) ^ 2 := by
          have : ∑ W₁, ∑ b : Bool, (φI (Sum.inl (W₁, b)) x) ^ 2 = (∑ W₁, α W₁) * (φ x) ^ 2 := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun W₁ _ => ?_
            rw [Fintype.sum_bool]
            by_cases hx : x ∈ W₁ ∩ Y
            · simp only [φI, Sum.elim_inl, Bool.false_eq_true, hx, ↓reduceIte, not_true_eq_false,
                zero_pow (by norm_num : 2 ≠ 0), add_zero, mul_pow, Real.sq_sqrt (hα0 W₁)]
            · simp only [φI, Sum.elim_inl, Bool.false_eq_true, hx, ↓reduceIte, not_false_eq_true,
                zero_pow (by norm_num : 2 ≠ 0), zero_add, mul_pow, Real.sq_sqrt (hα0 W₁)]
          rw [this, hα1, one_mul]
        have h2 : ∑ W₂, ∑ b : Bool, (φI (Sum.inr (Sum.inr (W₂, b))) x) ^ 2 = (φ' x) ^ 2 := by
          have : ∑ W₂, ∑ b : Bool, (φI (Sum.inr (Sum.inr (W₂, b))) x) ^ 2 = (∑ W₂, β W₂) * (φ' x) ^ 2 := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun W₂ _ => ?_
            rw [Fintype.sum_bool]
            by_cases hx : x ∈ W₂ ∩ Y'
            · simp only [φI, Sum.elim_inr, Bool.false_eq_true, hx, ↓reduceIte, not_true_eq_false,
                zero_pow (by norm_num : 2 ≠ 0), add_zero, mul_pow, Real.sq_sqrt (hβ0 W₂)]
            · simp only [φI, Sum.elim_inr, Bool.false_eq_true, hx, ↓reduceIte, not_false_eq_true,
                zero_pow (by norm_num : 2 ≠ 0), zero_add, mul_pow, Real.sq_sqrt (hβ0 W₂)]
          rw [this, hβ1, one_mul]
        have h3 : ∑ _ : Unit, (φI (Sum.inr (Sum.inl ())) x) ^ 2 = (ψ x) ^ 2 := by simp [φI]
        rw [h1, h2, h3]
        linarith [(gasCutoffs_props O w hw τ x).2.2.2]
      have hj := opBinEnt_trace_jensen_fintype hL hEnt φI ΓI hsum1 (fun i => by
        rcases i with ⟨W₁, b⟩ | (_ | ⟨W₂, b⟩)
        · cases b
          · exact isOneParticleDM_proj_mul _ (f.dm_admissible W₁).1
          · exact isOneParticleDM_proj_mul _ hγDM
        · exact hγDM
        · cases b
          · exact isOneParticleDM_proj_mul _ (Φt.dm_admissible W₂).1
          · exact isOneParticleDM_proj_mul _ hγDM)
      have hRhs : ∑ i : ι, diagReal (φI i) * ΓI i * diagReal (φI i) = Ξ.dm W := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
          ← add_assoc]
        have hPX_ne' : marginalLaw f.heavyLaw X (W ∩ X) ≠ 0 := hPX_ne
        have hPX'_ne' : marginalLaw (translateState Φ t).heavyLaw X' (W ∩ X') ≠ 0 := hPX'_ne
        have hdm_eq : Ξ.dm W =
            (∑ W₁, if W₁ ∩ X = W ∩ X then ((f.heavyLaw W₁ / PX (W ∩ X) : ℝ) : ℂ) •
              (diagReal φ * (projMatrix (Finset.univ \ (W₁ ∩ Y)) * f.dm W₁ *
                projMatrix (Finset.univ \ (W₁ ∩ Y)) +
                projMatrix (W₁ ∩ Y) * γ * projMatrix (W₁ ∩ Y)) * diagReal φ) else 0) +
            diagReal ψ * γ * diagReal ψ +
            (∑ W₂, if W₂ ∩ X' = W ∩ X' then ((Φt.heavyLaw W₂ / PX' (W ∩ X') : ℝ) : ℂ) •
              (diagReal φ' * (projMatrix (Finset.univ \ (W₂ ∩ Y')) * Φt.dm W₂ *
                projMatrix (Finset.univ \ (W₂ ∩ Y')) +
                projMatrix (W₂ ∩ Y') * γ * projMatrix (W₂ ∩ Y')) * diagReal φ') else 0) := by
          dsimp only [Ξ, gluedStateE]
          rw [if_pos hWsub, if_neg hPX_ne', if_neg hPX'_ne']
        rw [hdm_eq]
        congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun W₁ _ => ?_
            rw [Fintype.sum_bool]
            ext x y
            simp only [Matrix.add_apply, diagReal_mul_matrix_mul_diagReal_apply]
            by_cases heq : W₁ ∩ X = W ∩ X
            · simp only [heq, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
                diagReal_mul_matrix_mul_diagReal_apply, Matrix.add_apply,
                projMatrix_mul_matrix_mul_projMatrix_apply]
              have hsq : (Real.sqrt (f.heavyLaw W₁ / PX (W ∩ X)) : ℂ) *
                  (Real.sqrt (f.heavyLaw W₁ / PX (W ∩ X)) : ℂ) =
                  ((f.heavyLaw W₁ / PX (W ∩ X) : ℝ) : ℂ) := by
                exact_mod_cast Real.mul_self_sqrt (div_nonneg (f.heavyLaw_nonneg W₁) hPX_pos.le)
              by_cases hx : x ∈ W₁ ∩ Y
              · by_cases hy : y ∈ W₁ ∩ Y
                · simp only [φI, ΓI, Sum.elim_inl, Bool.false_eq_true, α, heq, hx, hy, Finset.mem_sdiff,
                    Finset.mem_univ, true_and, not_true_eq_false, and_self, ↓reduceIte,
                    Complex.ofReal_zero, zero_mul, mul_zero, add_zero, zero_add,
                    Complex.ofReal_mul, projMatrix_mul_matrix_mul_projMatrix_apply]
                  calc _ = (Real.sqrt (f.heavyLaw W₁ / PX (W ∩ X)) : ℂ) *
                          (Real.sqrt (f.heavyLaw W₁ / PX (W ∩ X)) : ℂ) *
                          ((φ x : ℂ) * γ x y * (φ y : ℂ)) := by ring
                    _ = _ := by rw [hsq]
                · simp only [φI, ΓI, Sum.elim_inl, Bool.false_eq_true, hx, hy, ↓reduceIte,
                    Finset.mem_sdiff, Finset.mem_univ, true_and, and_false, false_and,
                    not_true_eq_false, not_false_eq_true, Complex.ofReal_zero, zero_mul,
                    mul_zero, add_zero, zero_add]
              · by_cases hy : y ∈ W₁ ∩ Y
                · simp only [φI, ΓI, Sum.elim_inl, Bool.false_eq_true, hx, hy, ↓reduceIte,
                    Finset.mem_sdiff, Finset.mem_univ, true_and, and_false, false_and,
                    not_true_eq_false, not_false_eq_true, Complex.ofReal_zero, zero_mul,
                    mul_zero, add_zero, zero_add]
                · simp only [φI, ΓI, Sum.elim_inl, Bool.false_eq_true, α, heq, hx, hy, Finset.mem_sdiff,
                    Finset.mem_univ, true_and, not_false_eq_true, and_self, ↓reduceIte,
                    Complex.ofReal_zero, zero_mul, mul_zero, add_zero, zero_add,
                    Complex.ofReal_mul, projMatrix_mul_matrix_mul_projMatrix_apply]
                  calc _ = (Real.sqrt (f.heavyLaw W₁ / PX (W ∩ X)) : ℂ) *
                          (Real.sqrt (f.heavyLaw W₁ / PX (W ∩ X)) : ℂ) *
                          ((φ x : ℂ) * f.dm W₁ x y * (φ y : ℂ)) := by ring
                    _ = _ := by rw [hsq]
            · simp [φI, α, heq]
          · simp [φI, ΓI]
        · refine Finset.sum_congr rfl fun W₂ _ => ?_
          rw [Fintype.sum_bool]
          ext x y
          simp only [Matrix.add_apply, diagReal_mul_matrix_mul_diagReal_apply]
          by_cases heq : W₂ ∩ X' = W ∩ X'
          · simp only [heq, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
              diagReal_mul_matrix_mul_diagReal_apply, Matrix.add_apply,
              projMatrix_mul_matrix_mul_projMatrix_apply]
            have hsq : (Real.sqrt (Φt.heavyLaw W₂ / PX' (W ∩ X')) : ℂ) *
                (Real.sqrt (Φt.heavyLaw W₂ / PX' (W ∩ X')) : ℂ) =
                ((Φt.heavyLaw W₂ / PX' (W ∩ X') : ℝ) : ℂ) := by
              exact_mod_cast Real.mul_self_sqrt (div_nonneg (Φt.heavyLaw_nonneg W₂) hPX'_pos.le)
            by_cases hx : x ∈ W₂ ∩ Y'
            · by_cases hy : y ∈ W₂ ∩ Y'
              · simp only [φI, ΓI, Sum.elim_inr, Bool.false_eq_true, β, heq, hx, hy, Finset.mem_sdiff,
                  Finset.mem_univ, true_and, not_true_eq_false, and_self, ↓reduceIte,
                  Complex.ofReal_zero, zero_mul, mul_zero, add_zero, zero_add,
                  Complex.ofReal_mul, projMatrix_mul_matrix_mul_projMatrix_apply]
                calc _ = (Real.sqrt (Φt.heavyLaw W₂ / PX' (W ∩ X')) : ℂ) *
                        (Real.sqrt (Φt.heavyLaw W₂ / PX' (W ∩ X')) : ℂ) *
                        ((φ' x : ℂ) * γ x y * (φ' y : ℂ)) := by ring
                  _ = _ := by rw [hsq]
              · simp only [φI, ΓI, Sum.elim_inr, Bool.false_eq_true, hx, hy, ↓reduceIte,
                  Finset.mem_sdiff, Finset.mem_univ, true_and, and_false, false_and,
                  not_true_eq_false, not_false_eq_true, Complex.ofReal_zero, zero_mul,
                  mul_zero, add_zero, zero_add]
            · by_cases hy : y ∈ W₂ ∩ Y'
              · simp only [φI, ΓI, Sum.elim_inr, Bool.false_eq_true, hx, hy, ↓reduceIte,
                  Finset.mem_sdiff, Finset.mem_univ, true_and, and_false, false_and,
                  not_true_eq_false, not_false_eq_true, Complex.ofReal_zero, zero_mul,
                  mul_zero, add_zero, zero_add]
              · simp only [φI, ΓI, Sum.elim_inr, Bool.false_eq_true, β, heq, hx, hy, Finset.mem_sdiff,
                  Finset.mem_univ, true_and, not_false_eq_true, and_self, ↓reduceIte,
                  Complex.ofReal_zero, zero_mul, mul_zero, add_zero, zero_add,
                  Complex.ofReal_mul, projMatrix_mul_matrix_mul_projMatrix_apply]
                calc _ = (Real.sqrt (Φt.heavyLaw W₂ / PX' (W ∩ X')) : ℂ) *
                        (Real.sqrt (Φt.heavyLaw W₂ / PX' (W ∩ X')) : ℂ) *
                        ((φ' x : ℂ) * Φt.dm W₂ x y * (φ' y : ℂ)) := by ring
                  _ = _ := by rw [hsq]
          · simp [φI, β, heq]
      have hLhs : ∑ i : ι, ((diagReal (φI i) * opBinEnt (ΓI i) * diagReal (φI i)).trace).re =
          (∑ W₁, if W₁ ∩ X = W ∩ X then (f.heavyLaw W₁ / PX (W ∩ X)) *
            (((diagReal φ * opBinEnt (projMatrix (Finset.univ \ (W₁ ∩ Y)) * f.dm W₁ *
                projMatrix (Finset.univ \ (W₁ ∩ Y))) * diagReal φ).trace).re +
              ((diagReal φ * opBinEnt (projMatrix (W₁ ∩ Y) * γ * projMatrix (W₁ ∩ Y)) * diagReal φ).trace).re) else 0) +
          ((diagReal ψ * opBinEnt γ * diagReal ψ).trace).re +
          (∑ W₂, if W₂ ∩ X' = W ∩ X' then (Φt.heavyLaw W₂ / PX' (W ∩ X')) *
            (((diagReal φ' * opBinEnt (projMatrix (Finset.univ \ (W₂ ∩ Y')) * Φt.dm W₂ *
                projMatrix (Finset.univ \ (W₂ ∩ Y'))) * diagReal φ').trace).re +
              ((diagReal φ' * opBinEnt (projMatrix (W₂ ∩ Y') * γ * projMatrix (W₂ ∩ Y')) * diagReal φ').trace).re) else 0) := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
          ← add_assoc]
        congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun W₁ _ => ?_
            rw [Fintype.sum_bool]
            simp only [diagReal_mul_trace_re]
            by_cases heq : W₁ ∩ X = W ∩ X
            · simp only [heq, ↓reduceIte, mul_add, Finset.mul_sum]
              rw [add_comm]; congr 1
              · refine Finset.sum_congr rfl fun x _ => ?_
                by_cases hx : x ∈ W₁ ∩ Y
                · have hxBc : x ∉ Finset.univ \ (W₁ ∩ Y) := by simp [hx]
                  simp [φI, ΓI, Bool.false_eq_true, hx, opBinEnt_proj_diag_zero _ (f.dm_admissible W₁).1 hxBc]
                · simp only [φI, ΓI, Sum.elim_inl, Bool.false_eq_true, α, heq, hx, ↓reduceIte, not_false_eq_true,
                    mul_pow, Real.sq_sqrt (div_nonneg (f.heavyLaw_nonneg W₁) hPX_pos.le)]
                  ring
              · refine Finset.sum_congr rfl fun x _ => ?_
                by_cases hx : x ∈ W₁ ∩ Y
                · simp only [φI, ΓI, Sum.elim_inl, Bool.false_eq_true, α, heq, hx, ↓reduceIte,
                    mul_pow, Real.sq_sqrt (div_nonneg (f.heavyLaw_nonneg W₁) hPX_pos.le)]
                  ring
                · simp [φI, ΓI, Bool.false_eq_true, hx, opBinEnt_proj_diag_zero _ hγDM hx]
            · simp [φI, Sum.elim_inl, Bool.false_eq_true, α, heq]
          · simp [φI, ΓI]
        · refine Finset.sum_congr rfl fun W₂ _ => ?_
          rw [Fintype.sum_bool]
          simp only [diagReal_mul_trace_re]
          by_cases heq : W₂ ∩ X' = W ∩ X'
          · simp only [heq, ↓reduceIte, mul_add, Finset.mul_sum]
            rw [add_comm]; congr 1
            · refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hx : x ∈ W₂ ∩ Y'
              · have hxBc : x ∉ Finset.univ \ (W₂ ∩ Y') := by simp [hx]
                simp [φI, ΓI, Bool.false_eq_true, hx, opBinEnt_proj_diag_zero _ (Φt.dm_admissible W₂).1 hxBc]
              · simp only [φI, ΓI, Sum.elim_inr, Bool.false_eq_true, β, heq, hx, ↓reduceIte, not_false_eq_true,
                  mul_pow, Real.sq_sqrt (div_nonneg (Φt.heavyLaw_nonneg W₂) hPX'_pos.le)]
                ring
            · refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hx : x ∈ W₂ ∩ Y'
              · simp only [φI, ΓI, Sum.elim_inr, Bool.false_eq_true, β, heq, hx, ↓reduceIte,
                  mul_pow, Real.sq_sqrt (div_nonneg (Φt.heavyLaw_nonneg W₂) hPX'_pos.le)]
                ring
              · simp [φI, ΓI, Bool.false_eq_true, hx, opBinEnt_proj_diag_zero _ hγDM hx]
          · simp [φI, Sum.elim_inr, Bool.false_eq_true, β, heq]
      rw [hLhs, hRhs] at hj
      exact hj
    -- Combine elecEnergy - T * trBinEnt - μL |W| per W, then sum over W
    let E1 (W₁ : Finset (Torus d L)) : ℝ :=
      elecEnergy U μ (W₁ ∩ X) (diagReal φ * (projMatrix (Finset.univ \ (W₁ ∩ Y)) * f.dm W₁ *
        projMatrix (Finset.univ \ (W₁ ∩ Y))) * diagReal φ) -
      T * ((diagReal φ * opBinEnt (projMatrix (Finset.univ \ (W₁ ∩ Y)) * f.dm W₁ *
        projMatrix (Finset.univ \ (W₁ ∩ Y))) * diagReal φ).trace).re +
      (elecEnergy U μ (W₁ ∩ X) (diagReal φ * (projMatrix (W₁ ∩ Y) * γ * projMatrix (W₁ ∩ Y)) * diagReal φ) -
      T * ((diagReal φ * opBinEnt (projMatrix (W₁ ∩ Y) * γ * projMatrix (W₁ ∩ Y)) * diagReal φ).trace).re) -
      μL * ((W₁ ∩ X).card : ℝ)
    let E2 (W₂ : Finset (Torus d L)) : ℝ :=
      elecEnergy U μ (W₂ ∩ X') (diagReal φ' * (projMatrix (Finset.univ \ (W₂ ∩ Y')) * Φt.dm W₂ *
        projMatrix (Finset.univ \ (W₂ ∩ Y'))) * diagReal φ') -
      T * ((diagReal φ' * opBinEnt (projMatrix (Finset.univ \ (W₂ ∩ Y')) * Φt.dm W₂ *
        projMatrix (Finset.univ \ (W₂ ∩ Y'))) * diagReal φ').trace).re +
      (elecEnergy U μ (W₂ ∩ X') (diagReal φ' * (projMatrix (W₂ ∩ Y') * γ * projMatrix (W₂ ∩ Y')) * diagReal φ') -
      T * ((diagReal φ' * opBinEnt (projMatrix (W₂ ∩ Y') * γ * projMatrix (W₂ ∩ Y')) * diagReal φ').trace).re) -
      μL * ((W₂ ∩ X').card : ℝ)
    let Eψ : ℝ :=
      ((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) *
        (diagReal ψ * γ * diagReal ψ)).trace.re -
      T * ((diagReal ψ * opBinEnt γ * diagReal ψ).trace).re
    have hW_le : ∀ W : Finset (Torus d L),
        Ξ.heavyLaw W * (elecEnergy U μ W (Ξ.dm W) - T * trBinEnt (Ξ.dm W) - μL * (W.card : ℝ)) ≤
        if W ⊆ X ∪ X' then
          PX' (W ∩ X') * (∑ W₁, if W₁ ∩ X = W ∩ X then f.heavyLaw W₁ * E1 W₁ else 0) +
          Ξ.heavyLaw W * Eψ +
          PX (W ∩ X) * (∑ W₂, if W₂ ∩ X' = W ∩ X' then Φt.heavyLaw W₂ * E2 W₂ else 0)
        else 0 := by
      intro W
      by_cases hWsub : W ⊆ X ∪ X'
      · simp only [hWsub, ↓reduceIte]
        by_cases hWne : Ξ.heavyLaw W = 0
        · have hPmul : Ξ.heavyLaw W = PX (W ∩ X) * PX' (W ∩ X') := by
            change (if W ⊆ X ∪ X' then PX (W ∩ X) * PX' (W ∩ X') else 0) = _
            rw [if_pos hWsub]
          rw [hPmul] at hWne
          rcases mul_eq_zero.mp hWne with hPX0 | hPX'0
          · have hzero1 : ∀ W₁, W₁ ∩ X = W ∩ X → f.heavyLaw W₁ = 0 := fun W₁ heq => by
              have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun W' _ => by
                split_ifs; exact f.heavyLaw_nonneg W'; exact le_rfl)).mp hPX0 W₁ (Finset.mem_univ W₁)
              simp only [heq, ↓reduceIte] at h0; exact h0
            have hs1 : (∑ W₁, if W₁ ∩ X = W ∩ X then f.heavyLaw W₁ * E1 W₁ else 0) = 0 :=
              Finset.sum_eq_zero fun W₁ _ => by split_ifs with h; simp [hzero1 W₁ h]; rfl
            rw [hPmul, hPX0, hs1]; simp
          · have hzero2 : ∀ W₂, W₂ ∩ X' = W ∩ X' → Φt.heavyLaw W₂ = 0 := fun W₂ heq => by
              have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun W' _ => by
                split_ifs; exact Φt.heavyLaw_nonneg W'; exact le_rfl)).mp hPX'0 W₂ (Finset.mem_univ W₂)
              simp only [heq, ↓reduceIte] at h0; exact h0
            have hs2 : (∑ W₂, if W₂ ∩ X' = W ∩ X' then Φt.heavyLaw W₂ * E2 W₂ else 0) = 0 :=
              Finset.sum_eq_zero fun W₂ _ => by split_ifs with h; simp [hzero2 W₂ h]; rfl
            rw [hPmul, hPX'0, hs2]; simp
        · have hPmul : Ξ.heavyLaw W = PX (W ∩ X) * PX' (W ∩ X') := by
            change (if W ⊆ X ∪ X' then PX (W ∩ X) * PX' (W ∩ X') else 0) = _
            rw [if_pos hWsub]
          have hPX_ne : PX (W ∩ X) ≠ 0 := left_ne_zero_of_mul (hPmul ▸ hWne)
          have hPX'_ne : PX' (W ∩ X') ≠ 0 := right_ne_zero_of_mul (hPmul ▸ hWne)
          have hPX_ne' : marginalLaw f.heavyLaw X (W ∩ X) ≠ 0 := hPX_ne
          have hPX'_ne' : marginalLaw (translateState Φ t).heavyLaw X' (W ∩ X') ≠ 0 := hPX'_ne
          have hdmW : Ξ.dm W =
              (∑ W₁, if W₁ ∩ X = W ∩ X then ((f.heavyLaw W₁ / PX (W ∩ X) : ℝ) : ℂ) •
                (diagReal φ * (projMatrix (Finset.univ \ (W₁ ∩ Y)) * f.dm W₁ *
                  projMatrix (Finset.univ \ (W₁ ∩ Y)) +
                  projMatrix (W₁ ∩ Y) * γ * projMatrix (W₁ ∩ Y)) * diagReal φ) else 0) +
              diagReal ψ * γ * diagReal ψ +
              (∑ W₂, if W₂ ∩ X' = W ∩ X' then ((Φt.heavyLaw W₂ / PX' (W ∩ X') : ℝ) : ℂ) •
                (diagReal φ' * (projMatrix (Finset.univ \ (W₂ ∩ Y')) * Φt.dm W₂ *
                  projMatrix (Finset.univ \ (W₂ ∩ Y')) +
                  projMatrix (W₂ ∩ Y') * γ * projMatrix (W₂ ∩ Y')) * diagReal φ') else 0) := by
            dsimp only [Ξ, gluedStateE]
            rw [if_pos hWsub, if_neg hPX_ne', if_neg hPX'_ne']
          have hEq1 : ∀ W₁, W₁ ∩ X = W ∩ X → ∀ M : Matrix (Torus d L) (Torus d L) ℂ,
              elecEnergy U μ W (diagReal φ * M * diagReal φ) =
              elecEnergy U μ (W₁ ∩ X) (diagReal φ * M * diagReal φ) := by
            intro W₁ heq M
            cases U with
            | infinite => rfl
            | finite u =>
              unfold elecEnergy; dsimp only; congr 2
              have hW_int : W ∩ X = W₁ ∩ X := heq.symm
              calc ∑ x ∈ W, ((diagReal φ * M * diagReal φ) x x).re
                  = ∑ x ∈ W ∩ X, ((diagReal φ * M * diagReal φ) x x).re :=
                    (Finset.sum_subset Finset.inter_subset_left fun x hx hnot => by
                      have hxX : x ∉ X := fun h => hnot (Finset.mem_inter.mpr ⟨hx, h⟩)
                      have hxX' : x ∈ X' := by
                        rcases Finset.mem_union.mp (hWsub hx) with h | h
                        · exact absurd h hxX
                        · exact h
                      have h0 : distToComp Oτ x = 0 := (Finset.mem_filter.mp hxX').2
                      have hle : distToComp (O.image (· + τ)) x ≤ w := by dsimp only [Oτ] at h0; omega
                      have hφ0 : φ x = 0 := gasPhi_eq_zero_of_le hw hU (by dsimp only [O] at hle; exact hle)
                      simp [diagReal_mul_matrix_mul_diagReal_apply, hφ0]).symm
                _ = ∑ x ∈ W₁ ∩ X, ((diagReal φ * M * diagReal φ) x x).re := by rw [hW_int]
          have hEq2 : ∀ W₂, W₂ ∩ X' = W ∩ X' → ∀ M : Matrix (Torus d L) (Torus d L) ℂ,
              elecEnergy U μ W (diagReal φ' * M * diagReal φ') =
              elecEnergy U μ (W₂ ∩ X') (diagReal φ' * M * diagReal φ') := by
            intro W₂ heq M
            cases U with
            | infinite => rfl
            | finite u =>
              unfold elecEnergy; dsimp only; congr 2
              calc ∑ x ∈ W, ((diagReal φ' * M * diagReal φ') x x).re
                  = ∑ x ∈ W ∩ X', ((diagReal φ' * M * diagReal φ') x x).re :=
                    (Finset.sum_subset Finset.inter_subset_left fun x hx hnot => by
                      have hxX' : x ∉ X' := fun h => hnot (Finset.mem_inter.mpr ⟨hx, h⟩)
                      have hxX : x ∈ X := by
                        rcases Finset.mem_union.mp (hWsub hx) with h | h
                        · exact h
                        · exact absurd h hxX'
                      have hv : 2 * w ≤ distToComp Oτ x := (Finset.mem_filter.mp hxX).2
                      have hv' : w ≤ distToComp Oτ x := by omega
                      simp [diagReal_mul_matrix_mul_diagReal_apply, φ', gasPhiPrime_eq_zero_of_ge hw hv']).symm
                _ = ∑ x ∈ W₂ ∩ X', ((diagReal φ' * M * diagReal φ') x x).re := by rw [heq]
          have hEqψ : elecEnergy U μ W (diagReal ψ * γ * diagReal ψ) =
              ((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) *
                (diagReal ψ * γ * diagReal ψ)).trace.re := by
            cases U with
            | infinite => simp [elecEnergy]
            | finite u =>
              unfold elecEnergy; dsimp only
              have h0 : ∑ x ∈ W, ((diagReal ψ * γ * diagReal ψ) x x).re = 0 := by
                refine Finset.sum_eq_zero fun x hx => ?_
                rcases Finset.mem_union.mp (hWsub hx) with hxX | hxX'
                · have hψ0 : ψ x = 0 := gasCutoff_eq_zero_of_ge hw (Finset.mem_filter.mp hxX).2
                  simp [diagReal_mul_matrix_mul_diagReal_apply, hψ0]
                · have hψ0 : ψ x = 0 := gasCutoff_eq_zero_of_zero hw hU (Finset.mem_filter.mp hxX').2
                  simp [diagReal_mul_matrix_mul_diagReal_apply, hψ0]
              rw [h0, mul_zero, add_zero]
          have hElecW : elecEnergy U μ W (Ξ.dm W) =
              (∑ W₁, if W₁ ∩ X = W ∩ X then (f.heavyLaw W₁ / PX (W ∩ X)) *
                (elecEnergy U μ (W₁ ∩ X) (diagReal φ * (projMatrix (Finset.univ \ (W₁ ∩ Y)) * f.dm W₁ *
                  projMatrix (Finset.univ \ (W₁ ∩ Y))) * diagReal φ) +
                elecEnergy U μ (W₁ ∩ X) (diagReal φ * (projMatrix (W₁ ∩ Y) * γ *
                  projMatrix (W₁ ∩ Y)) * diagReal φ)) else 0) +
              ((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) *
                (diagReal ψ * γ * diagReal ψ)).trace.re +
              (∑ W₂, if W₂ ∩ X' = W ∩ X' then (Φt.heavyLaw W₂ / PX' (W ∩ X')) *
                (elecEnergy U μ (W₂ ∩ X') (diagReal φ' * (projMatrix (Finset.univ \ (W₂ ∩ Y')) * Φt.dm W₂ *
                  projMatrix (Finset.univ \ (W₂ ∩ Y'))) * diagReal φ') +
                elecEnergy U μ (W₂ ∩ X') (diagReal φ' * (projMatrix (W₂ ∩ Y') * γ *
                  projMatrix (W₂ ∩ Y')) * diagReal φ')) else 0) := by
            rw [hdmW, elecEnergy_add, elecEnergy_add, hEqψ, elecEnergy_sum, elecEnergy_sum]
            congr 1
            · congr 1
              · refine Finset.sum_congr rfl fun W₁ _ => ?_
                by_cases heq : W₁ ∩ X = W ∩ X
                · simp only [heq, ↓reduceIte]
                  rw [elecEnergy_smul, hEq1 W₁ heq, Matrix.mul_add, Matrix.add_mul, elecEnergy_add, heq]
                · simp [heq, elecEnergy_zero]
            · refine Finset.sum_congr rfl fun W₂ _ => ?_
              by_cases heq : W₂ ∩ X' = W ∩ X'
              · simp only [heq, ↓reduceIte]
                rw [elecEnergy_smul, hEq2 W₂ heq, Matrix.mul_add, Matrix.add_mul, elecEnergy_add, heq]
              · simp [heq, elecEnergy_zero]
          have hCardW : (W.card : ℝ) = ((W ∩ X).card : ℝ) + ((W ∩ X').card : ℝ) := by
            have hu : W = (W ∩ X) ∪ (W ∩ X') := by
              rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hWsub]
            have hd : Disjoint (W ∩ X) (W ∩ X') :=
              hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
            conv_lhs => rw [hu, Finset.card_union_of_disjoint hd]
            push_cast; rfl
          have hCardW1 : μL * ((W ∩ X).card : ℝ) =
              ∑ W₁, if W₁ ∩ X = W ∩ X then (f.heavyLaw W₁ / PX (W ∩ X)) * (μL * ((W₁ ∩ X).card : ℝ)) else 0 := by
            have : (∑ W₁, if W₁ ∩ X = W ∩ X then f.heavyLaw W₁ / PX (W ∩ X) else 0) = 1 := by
              have : (∑ W₁, if W₁ ∩ X = W ∩ X then f.heavyLaw W₁ / PX (W ∩ X) else 0) =
                  (∑ W₁, if W₁ ∩ X = W ∩ X then f.heavyLaw W₁ else 0) / PX (W ∩ X) := by
                rw [Finset.sum_div]; refine Finset.sum_congr rfl fun W₁ _ => by split_ifs <;> simp
              rw [this]; exact div_self hPX_ne
            conv_lhs => rw [← one_mul (μL * ((W ∩ X).card : ℝ)), ← this, Finset.sum_mul]
            refine Finset.sum_congr rfl fun W₁ _ => ?_
            by_cases heq : W₁ ∩ X = W ∩ X
            · simp only [heq, ↓reduceIte]
            · simp [heq]
          have hCardW2 : μL * ((W ∩ X').card : ℝ) =
              ∑ W₂, if W₂ ∩ X' = W ∩ X' then (Φt.heavyLaw W₂ / PX' (W ∩ X')) * (μL * ((W₂ ∩ X').card : ℝ)) else 0 := by
            have : (∑ W₂, if W₂ ∩ X' = W ∩ X' then Φt.heavyLaw W₂ / PX' (W ∩ X') else 0) = 1 := by
              have : (∑ W₂, if W₂ ∩ X' = W ∩ X' then Φt.heavyLaw W₂ / PX' (W ∩ X') else 0) =
                  (∑ W₂, if W₂ ∩ X' = W ∩ X' then Φt.heavyLaw W₂ else 0) / PX' (W ∩ X') := by
                rw [Finset.sum_div]; refine Finset.sum_congr rfl fun W₂ _ => by split_ifs <;> simp
              rw [this]; exact div_self hPX'_ne
            conv_lhs => rw [← one_mul (μL * ((W ∩ X').card : ℝ)), ← this, Finset.sum_mul]
            refine Finset.sum_congr rfl fun W₂ _ => ?_
            by_cases heq : W₂ ∩ X' = W ∩ X'
            · simp only [heq, ↓reduceIte]
            · simp [heq]
          have hEnt_le := hEntW W hWne
          have hSub_le : elecEnergy U μ W (Ξ.dm W) - T * trBinEnt (Ξ.dm W) - μL * (W.card : ℝ) ≤
              (∑ W₁, if W₁ ∩ X = W ∩ X then (f.heavyLaw W₁ / PX (W ∩ X)) * E1 W₁ else 0) +
              Eψ +
              (∑ W₂, if W₂ ∩ X' = W ∩ X' then (Φt.heavyLaw W₂ / PX' (W ∩ X')) * E2 W₂ else 0) := by
            have h1 : (∑ W₁, if W₁ ∩ X = W ∩ X then (f.heavyLaw W₁ / PX (W ∩ X)) * E1 W₁ else 0) =
                (∑ W₁, if W₁ ∩ X = W ∩ X then (f.heavyLaw W₁ / PX (W ∩ X)) *
                  (elecEnergy U μ (W₁ ∩ X) (diagReal φ * (projMatrix (Finset.univ \ (W₁ ∩ Y)) * f.dm W₁ *
                    projMatrix (Finset.univ \ (W₁ ∩ Y))) * diagReal φ) +
                  elecEnergy U μ (W₁ ∩ X) (diagReal φ * (projMatrix (W₁ ∩ Y) * γ *
                    projMatrix (W₁ ∩ Y)) * diagReal φ)) else 0) -
                T * (∑ W₁, if W₁ ∩ X = W ∩ X then (f.heavyLaw W₁ / PX (W ∩ X)) *
                  (((diagReal φ * opBinEnt (projMatrix (Finset.univ \ (W₁ ∩ Y)) * f.dm W₁ *
                    projMatrix (Finset.univ \ (W₁ ∩ Y))) * diagReal φ).trace).re +
                  ((diagReal φ * opBinEnt (projMatrix (W₁ ∩ Y) * γ * projMatrix (W₁ ∩ Y)) * diagReal φ).trace).re) else 0) -
                (∑ W₁, if W₁ ∩ X = W ∩ X then (f.heavyLaw W₁ / PX (W ∩ X)) * (μL * ((W₁ ∩ X).card : ℝ)) else 0) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun W₁ _ => ?_
              by_cases heq : W₁ ∩ X = W ∩ X
              · simp only [heq, ↓reduceIte, E1]; ring
              · simp [heq]
            have h2 : (∑ W₂, if W₂ ∩ X' = W ∩ X' then (Φt.heavyLaw W₂ / PX' (W ∩ X')) * E2 W₂ else 0) =
                (∑ W₂, if W₂ ∩ X' = W ∩ X' then (Φt.heavyLaw W₂ / PX' (W ∩ X')) *
                  (elecEnergy U μ (W₂ ∩ X') (diagReal φ' * (projMatrix (Finset.univ \ (W₂ ∩ Y')) * Φt.dm W₂ *
                    projMatrix (Finset.univ \ (W₂ ∩ Y'))) * diagReal φ') +
                  elecEnergy U μ (W₂ ∩ X') (diagReal φ' * (projMatrix (W₂ ∩ Y') * γ *
                    projMatrix (W₂ ∩ Y')) * diagReal φ')) else 0) -
                T * (∑ W₂, if W₂ ∩ X' = W ∩ X' then (Φt.heavyLaw W₂ / PX' (W ∩ X')) *
                  (((diagReal φ' * opBinEnt (projMatrix (Finset.univ \ (W₂ ∩ Y')) * Φt.dm W₂ *
                    projMatrix (Finset.univ \ (W₂ ∩ Y'))) * diagReal φ').trace).re +
                  ((diagReal φ' * opBinEnt (projMatrix (W₂ ∩ Y') * γ * projMatrix (W₂ ∩ Y')) * diagReal φ').trace).re) else 0) -
                (∑ W₂, if W₂ ∩ X' = W ∩ X' then (Φt.heavyLaw W₂ / PX' (W ∩ X')) * (μL * ((W₂ ∩ X').card : ℝ)) else 0) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun W₂ _ => ?_
              by_cases heq : W₂ ∩ X' = W ∩ X'
              · simp only [heq, ↓reduceIte, E2]; ring
              · simp [heq]
            rw [hElecW, hCardW, mul_add, hCardW1, hCardW2, h1, h2]
            dsimp only [Eψ]; nlinarith
          have hmul := mul_le_mul_of_nonneg_left hSub_le (Ξ.heavyLaw_nonneg W)
          refine le_trans hmul (le_of_eq ?_)
          rw [mul_add, mul_add]; congr 1
          · congr 1
            rw [hPmul, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun W₁ _ => by split_ifs <;> [field_simp [hPX_ne]; simp]
          · rw [hPmul, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun W₂ _ => by split_ifs <;> [field_simp [hPX'_ne]; simp]
      · have hP0 : Ξ.heavyLaw W = 0 := by
          change (if W ⊆ X ∪ X' then PX (W ∩ X) * PX' (W ∩ X') else 0) = 0
          rw [if_neg hWsub]
        simp [hWsub, hP0]
    -- Sum hW_le over W
    have hSumW : ∑ W, Ξ.heavyLaw W * (elecEnergy U μ W (Ξ.dm W) - T * trBinEnt (Ξ.dm W) - μL * (W.card : ℝ)) ≤
        (∑ W₁, f.heavyLaw W₁ * E1 W₁) + Eψ + (∑ W₂, Φt.heavyLaw W₂ * E2 W₂) := by
      have h1 := Finset.sum_le_sum (s := Finset.univ) fun W _ => hW_le W
      refine le_trans h1 (le_of_eq ?_)
      rw [sum_powerset_disjoint_union hdisj _ (fun W hW => by simp [hW])]
      have hsub_all : ∀ S₁ ∈ X.powerset, ∀ S₂ ∈ X'.powerset, S₁ ∪ S₂ ⊆ X ∪ X' := fun S₁ hS₁ S₂ hS₂ =>
        Finset.union_subset_union (Finset.mem_powerset.mp hS₁) (Finset.mem_powerset.mp hS₂)
      have hstep : ∑ S₁ ∈ X.powerset, ∑ S₂ ∈ X'.powerset,
            (if S₁ ∪ S₂ ⊆ X ∪ X' then
              PX' ((S₁ ∪ S₂) ∩ X') * (∑ W₁, if W₁ ∩ X = (S₁ ∪ S₂) ∩ X then f.heavyLaw W₁ * E1 W₁ else 0) +
              Ξ.heavyLaw (S₁ ∪ S₂) * Eψ +
              PX ((S₁ ∪ S₂) ∩ X) * (∑ W₂, if W₂ ∩ X' = (S₁ ∪ S₂) ∩ X' then Φt.heavyLaw W₂ * E2 W₂ else 0)
            else 0) =
          (∑ S₁ ∈ X.powerset, ∑ S₂ ∈ X'.powerset,
            PX' S₂ * (∑ W₁, if W₁ ∩ X = S₁ then f.heavyLaw W₁ * E1 W₁ else 0)) +
          (∑ S₁ ∈ X.powerset, ∑ S₂ ∈ X'.powerset, PX S₁ * PX' S₂ * Eψ) +
          (∑ S₁ ∈ X.powerset, ∑ S₂ ∈ X'.powerset,
            PX S₁ * (∑ W₂, if W₂ ∩ X' = S₂ then Φt.heavyLaw W₂ * E2 W₂ else 0)) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S₁ hS₁ => Finset.sum_congr rfl fun S₂ hS₂ => ?_
        have hsub := hsub_all S₁ hS₁ S₂ hS₂
        have hLaw : Ξ.heavyLaw (S₁ ∪ S₂) = PX S₁ * PX' S₂ := by
          change (if S₁ ∪ S₂ ⊆ X ∪ X' then PX ((S₁ ∪ S₂) ∩ X) * PX' ((S₁ ∪ S₂) ∩ X') else 0) = _
          rw [if_pos hsub, (hInter S₁ hS₁ S₂ hS₂).1, (hInter S₁ hS₁ S₂ hS₂).2]
        simp only [hsub, ↓reduceIte, (hInter S₁ hS₁ S₂ hS₂).1, (hInter S₁ hS₁ S₂ hS₂).2, hLaw]
      rw [hstep]
      congr 1
      · congr 1
        · calc ∑ S₁ ∈ X.powerset, ∑ S₂ ∈ X'.powerset,
                  PX' S₂ * (∑ W₁, if W₁ ∩ X = S₁ then f.heavyLaw W₁ * E1 W₁ else 0)
              = ∑ S₁ ∈ X.powerset, (∑ S₂ ∈ X'.powerset, PX' S₂) *
                  (∑ W₁, if W₁ ∩ X = S₁ then f.heavyLaw W₁ * E1 W₁ else 0) :=
                Finset.sum_congr rfl fun S₁ _ => (Finset.sum_mul ..).symm
            _ = ∑ S₁ ∈ X.powerset, ∑ W₁, if W₁ ∩ X = S₁ then f.heavyLaw W₁ * E1 W₁ else 0 := by
                simp [hV1]
            _ = ∑ W₁, f.heavyLaw W₁ * E1 W₁ := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun W₁ _ => by
                  rw [Finset.sum_ite_eq]; simp [Finset.mem_powerset]
        · calc ∑ S₁ ∈ X.powerset, ∑ S₂ ∈ X'.powerset, PX S₁ * PX' S₂ * Eψ
              = (∑ S₁ ∈ X.powerset, PX S₁) * ((∑ S₂ ∈ X'.powerset, PX' S₂) * Eψ) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S₁ _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun S₂ _ => by ring
            _ = Eψ := by rw [hU1, hV1, one_mul, one_mul]
      · calc ∑ S₁ ∈ X.powerset, ∑ S₂ ∈ X'.powerset,
                PX S₁ * (∑ W₂, if W₂ ∩ X' = S₂ then Φt.heavyLaw W₂ * E2 W₂ else 0)
            = (∑ S₁ ∈ X.powerset, PX S₁) * ∑ S₂ ∈ X'.powerset,
                (∑ W₂, if W₂ ∩ X' = S₂ then Φt.heavyLaw W₂ * E2 W₂ else 0) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S₁ _ => (Finset.mul_sum ..).symm
          _ = ∑ S₂ ∈ X'.powerset, ∑ W₂, if W₂ ∩ X' = S₂ then Φt.heavyLaw W₂ * E2 W₂ else 0 := by
              simp [hU1]
          _ = ∑ W₂, Φt.heavyLaw W₂ * E2 W₂ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun W₂ _ => by
                rw [Finset.sum_ite_eq]; simp [Finset.mem_powerset]
    -- Bound E1 W₁ and E2 W₂ via hRemovePair
    have hE1_le : ∀ W₁ : Finset (Torus d L), E1 W₁ ≤
        elecEnergy U μ W₁ (diagReal φ * f.dm W₁ * diagReal φ) -
        T * ((diagReal φ * opBinEnt (f.dm W₁) * diagReal φ).trace).re -
        μL * (∑ x ∈ W₁, (φ x) ^ 2) +
        torusGradSq φ + (T * Real.log 2 + η) * (Y.card : ℝ) + εL * N +
        2 * ((((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
            p.1 ∉ W₁ ∧ p.2 ∈ W₁ ∩ Y ∧ torusAdj p.1 p.2).card : ℝ) +
          2 * (d : ℝ) * (((W₁.filter fun x => distToComp Oτ x = 2 * w).card : ℝ) +
            ((W₁.filter fun x => distToComp Oτ x = w).card : ℝ))) := by
      intro W₁
      have hWnew : ∀ x, φ x ≠ 0 → (x ∈ W₁ ∩ X ↔ x ∈ W₁ ∧ x ∉ W₁ ∩ Y) := fun x hφx => by
        have hv : w < distToComp Oτ x := (gasPhi_ne_zero_iff hw hU).mp hφx
        simp only [Finset.mem_inter, X, Y, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun ⟨_, _, h3⟩ => by omega⟩
        · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; by_contra hlt; exact h2 ⟨h1, hv, by omega⟩
      have hDisjW : Disjoint (W₁ ∩ X) (W₁ ∩ Y) :=
        hdisj_XY.mono Finset.inter_subset_right Finset.inter_subset_right
      have hr := hRemovePair Y φ hφ_Icc W₁ (W₁ ∩ X) hWnew hDisjW (f.dm W₁) (f.dm_admissible W₁)
      have hφ_sum : ∑ x ∈ W₁, (φ x) ^ 2 = ((W₁ ∩ X).card : ℝ) + ∑ x ∈ W₁ ∩ Y, (φ x) ^ 2 := by
        have h1 : ∑ x ∈ W₁, (φ x) ^ 2 = ∑ x ∈ W₁ ∩ (X ∪ Y), (φ x) ^ 2 :=
          (Finset.sum_subset Finset.inter_subset_left fun x hx hnot => by
            have h0 : φ x = 0 := by
              by_contra hne
              have : x ∈ X ∪ Y := hsupp_φ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩
              exact hnot (Finset.mem_inter.mpr ⟨hx, this⟩)
            simp [h0]).symm
        rw [h1, Finset.inter_union_distrib_left, Finset.sum_union hDisjW]
        congr 1
        calc ∑ x ∈ W₁ ∩ X, (φ x) ^ 2 = ∑ _x ∈ W₁ ∩ X, (1 : ℝ) := Finset.sum_congr rfl fun x hx => by
              dsimp only [φ]
              rw [gasPhi_eq_one_of_ge hw (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2]; norm_num
          _ = ((W₁ ∩ X).card : ℝ) := by simp
      have hB_le_Y : ∑ x ∈ W₁ ∩ Y, (φ x) ^ 2 ≤ (Y.card : ℝ) := by
        calc ∑ x ∈ W₁ ∩ Y, (φ x) ^ 2 ≤ ∑ _x ∈ W₁ ∩ Y, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
              obtain ⟨h1, h2⟩ := Set.mem_Icc.mp (hφ_Icc x); nlinarith
          _ = ((W₁ ∩ Y).card : ℝ) := by simp
          _ ≤ (Y.card : ℝ) := by exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      have hY_le_N : (Y.card : ℝ) ≤ N := by
        dsimp only [N]; exact_mod_cast (Finset.card_le_univ Y).trans_eq (card_univ_torus d L)
      have hB_nn : 0 ≤ ∑ x ∈ W₁ ∩ Y, (φ x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hμ_err : (μL - freePressureL d L T μ) * (∑ x ∈ W₁ ∩ Y, (φ x) ^ 2) ≤ η * (Y.card : ℝ) + εL * N := by
        have h1 := mul_le_mul_of_nonneg_right hμ_pL hB_nn
        have h2 := mul_le_mul_of_nonneg_left hB_le_Y hη.le
        have h3 := mul_le_mul_of_nonneg_left (hB_le_Y.trans hY_le_N) hεL_nn
        linarith
      have hμ_alg : -freePressureL d L T μ * ∑ x ∈ W₁ ∩ Y, (φ x) ^ 2 - μL * ((W₁ ∩ X).card : ℝ) =
          -μL * (∑ x ∈ W₁, (φ x) ^ 2) + (μL - freePressureL d L T μ) * ∑ x ∈ W₁ ∩ Y, (φ x) ^ 2 := by
        rw [hφ_sum]; ring
      have hpair := (hPair_split W₁ Y).trans (add_le_add le_rfl (hPair_Y W₁))
      dsimp only [E1] at *
      linarith [hr, hμ_alg, hμ_err, hpair]
    have hE2_le : ∀ W₂ : Finset (Torus d L), E2 W₂ ≤
        elecEnergy U μ W₂ (diagReal φ' * Φt.dm W₂ * diagReal φ') -
        T * ((diagReal φ' * opBinEnt (Φt.dm W₂) * diagReal φ').trace).re -
        μL * (∑ x ∈ W₂, (φ' x) ^ 2) +
        torusGradSq φ' + (T * Real.log 2 + η) * (Y'.card : ℝ) + εL * N +
        2 * ((((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
            p.1 ∉ W₂ ∧ p.2 ∈ W₂ ∩ Y' ∧ torusAdj p.1 p.2).card : ℝ) +
          (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
            p.1 ∈ Y' ∧ p.2 ∈ W₂ ∧ p.2 ∉ Y' ∧ torusAdj p.1 p.2).card : ℝ)) := by
      intro W₂
      have hWnew : ∀ x, φ' x ≠ 0 → (x ∈ W₂ ∩ X' ↔ x ∈ W₂ ∧ x ∉ W₂ ∩ Y') := fun x hφx => by
        have hv : distToComp Oτ x < w := (gasPhiPrime_ne_zero_iff hw hU).mp hφx
        simp only [Finset.mem_inter, X', Y', Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun ⟨_, h3, _⟩ => by omega⟩
        · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; by_contra hne; exact h2 ⟨h1, by omega, hv⟩
      have hDisjW : Disjoint (W₂ ∩ X') (W₂ ∩ Y') :=
        hdisj_X'Y'.mono Finset.inter_subset_right Finset.inter_subset_right
      have hr := hRemovePair Y' φ' hφ'_Icc W₂ (W₂ ∩ X') hWnew hDisjW (Φt.dm W₂) (Φt.dm_admissible W₂)
      have hφ'_sum : ∑ x ∈ W₂, (φ' x) ^ 2 = ((W₂ ∩ X').card : ℝ) + ∑ x ∈ W₂ ∩ Y', (φ' x) ^ 2 := by
        have h1 : ∑ x ∈ W₂, (φ' x) ^ 2 = ∑ x ∈ W₂ ∩ (X' ∪ Y'), (φ' x) ^ 2 :=
          (Finset.sum_subset Finset.inter_subset_left fun x hx hnot => by
            have h0 : φ' x = 0 := by
              by_contra hne
              have : x ∈ X' ∪ Y' := hsupp_φ' ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩
              exact hnot (Finset.mem_inter.mpr ⟨hx, this⟩)
            simp [h0]).symm
        rw [h1, Finset.inter_union_distrib_left, Finset.sum_union hDisjW]
        congr 1
        calc ∑ x ∈ W₂ ∩ X', (φ' x) ^ 2 = ∑ _x ∈ W₂ ∩ X', (1 : ℝ) := Finset.sum_congr rfl fun x hx => by
              dsimp only [φ', O]
              rw [gasPhiPrime_eq_one_of_zero (w := w) hU (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2]
              norm_num
          _ = ((W₂ ∩ X').card : ℝ) := by simp
      have hB_le_Y' : ∑ x ∈ W₂ ∩ Y', (φ' x) ^ 2 ≤ (Y'.card : ℝ) := by
        calc ∑ x ∈ W₂ ∩ Y', (φ' x) ^ 2 ≤ ∑ _x ∈ W₂ ∩ Y', (1 : ℝ) := Finset.sum_le_sum fun x _ => by
              obtain ⟨h1, h2⟩ := Set.mem_Icc.mp (hφ'_Icc x); nlinarith
          _ = ((W₂ ∩ Y').card : ℝ) := by simp
          _ ≤ (Y'.card : ℝ) := by exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      have hY'_le_N : (Y'.card : ℝ) ≤ N := by
        dsimp only [N]; exact_mod_cast (Finset.card_le_univ Y').trans_eq (card_univ_torus d L)
      have hB_nn : 0 ≤ ∑ x ∈ W₂ ∩ Y', (φ' x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hμ_err : (μL - freePressureL d L T μ) * (∑ x ∈ W₂ ∩ Y', (φ' x) ^ 2) ≤ η * (Y'.card : ℝ) + εL * N := by
        have h1 := mul_le_mul_of_nonneg_right hμ_pL hB_nn
        have h2 := mul_le_mul_of_nonneg_left hB_le_Y' hη.le
        have h3 := mul_le_mul_of_nonneg_left (hB_le_Y'.trans hY'_le_N) hεL_nn
        linarith
      have hμ_alg : -freePressureL d L T μ * ∑ x ∈ W₂ ∩ Y', (φ' x) ^ 2 - μL * ((W₂ ∩ X').card : ℝ) =
          -μL * (∑ x ∈ W₂, (φ' x) ^ 2) + (μL - freePressureL d L T μ) * ∑ x ∈ W₂ ∩ Y', (φ' x) ^ 2 := by
        rw [hφ'_sum]; ring
      have hpair := hPair_split W₂ Y'
      dsimp only [E2] at *
      linarith [hr, hμ_alg, hμ_err, hpair]
    have hSumE1 : ∑ W₁, f.heavyLaw W₁ * E1 W₁ ≤
        (∑ W₁, f.heavyLaw W₁ * (elecEnergy U μ W₁ (diagReal φ * f.dm W₁ * diagReal φ) -
          T * ((diagReal φ * opBinEnt (f.dm W₁) * diagReal φ).trace).re -
          μL * ∑ x ∈ W₁, (φ x) ^ 2)) +
        torusGradSq φ + (T * Real.log 2 + η) * (Y.card : ℝ) + εL * N +
        2 * ∑ W₁, f.heavyLaw W₁ *
          ((((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
              p.1 ∉ W₁ ∧ p.2 ∈ W₁ ∩ Y ∧ torusAdj p.1 p.2).card : ℝ) +
            2 * (d : ℝ) * (((W₁.filter fun x => distToComp Oτ x = 2 * w).card : ℝ) +
              ((W₁.filter fun x => distToComp Oτ x = w).card : ℝ))) := by
      have h1 := Finset.sum_le_sum (s := Finset.univ) fun W₁ _ =>
        mul_le_mul_of_nonneg_left (hE1_le W₁) (f.heavyLaw_nonneg W₁)
      refine le_trans h1 (le_of_eq ?_)
      have hsplit : ∀ W₁, f.heavyLaw W₁ *
          (elecEnergy U μ W₁ (diagReal φ * f.dm W₁ * diagReal φ) -
            T * ((diagReal φ * opBinEnt (f.dm W₁) * diagReal φ).trace).re -
            μL * ∑ x ∈ W₁, (φ x) ^ 2 +
            torusGradSq φ + (T * Real.log 2 + η) * (Y.card : ℝ) + εL * N +
            2 * ((((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
                p.1 ∉ W₁ ∧ p.2 ∈ W₁ ∩ Y ∧ torusAdj p.1 p.2).card : ℝ) +
              2 * (d : ℝ) * (((W₁.filter fun x => distToComp Oτ x = 2 * w).card : ℝ) +
                ((W₁.filter fun x => distToComp Oτ x = w).card : ℝ)))) =
          f.heavyLaw W₁ * (elecEnergy U μ W₁ (diagReal φ * f.dm W₁ * diagReal φ) -
            T * ((diagReal φ * opBinEnt (f.dm W₁) * diagReal φ).trace).re -
            μL * ∑ x ∈ W₁, (φ x) ^ 2) +
          f.heavyLaw W₁ * (torusGradSq φ + (T * Real.log 2 + η) * (Y.card : ℝ) + εL * N) +
          2 * (f.heavyLaw W₁ *
            ((((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
                p.1 ∉ W₁ ∧ p.2 ∈ W₁ ∩ Y ∧ torusAdj p.1 p.2).card : ℝ) +
              2 * (d : ℝ) * (((W₁.filter fun x => distToComp Oτ x = 2 * w).card : ℝ) +
                ((W₁.filter fun x => distToComp Oτ x = w).card : ℝ)))) := fun W₁ => by ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, f.heavyLaw_sum, one_mul]
      ring
    have hSumE2 : ∑ W₂, Φt.heavyLaw W₂ * E2 W₂ ≤
        (∑ W₂, Φt.heavyLaw W₂ * (elecEnergy U μ W₂ (diagReal φ' * Φt.dm W₂ * diagReal φ') -
          T * ((diagReal φ' * opBinEnt (Φt.dm W₂) * diagReal φ').trace).re -
          μL * ∑ x ∈ W₂, (φ' x) ^ 2)) +
        torusGradSq φ' + (T * Real.log 2 + η) * (Y'.card : ℝ) + εL * N +
        2 * ∑ W₂, Φt.heavyLaw W₂ *
          ((((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
              p.1 ∉ W₂ ∧ p.2 ∈ W₂ ∩ Y' ∧ torusAdj p.1 p.2).card : ℝ) +
            (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
              p.1 ∈ Y' ∧ p.2 ∈ W₂ ∧ p.2 ∉ Y' ∧ torusAdj p.1 p.2).card : ℝ)) := by
      have h1 := Finset.sum_le_sum (s := Finset.univ) fun W₂ _ =>
        mul_le_mul_of_nonneg_left (hE2_le W₂) (Φt.heavyLaw_nonneg W₂)
      refine le_trans h1 (le_of_eq ?_)
      have hsplit : ∀ W₂, Φt.heavyLaw W₂ *
          (elecEnergy U μ W₂ (diagReal φ' * Φt.dm W₂ * diagReal φ') -
            T * ((diagReal φ' * opBinEnt (Φt.dm W₂) * diagReal φ').trace).re -
            μL * ∑ x ∈ W₂, (φ' x) ^ 2 +
            torusGradSq φ' + (T * Real.log 2 + η) * (Y'.card : ℝ) + εL * N +
            2 * ((((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
                p.1 ∉ W₂ ∧ p.2 ∈ W₂ ∩ Y' ∧ torusAdj p.1 p.2).card : ℝ) +
              (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
                p.1 ∈ Y' ∧ p.2 ∈ W₂ ∧ p.2 ∉ Y' ∧ torusAdj p.1 p.2).card : ℝ))) =
          Φt.heavyLaw W₂ * (elecEnergy U μ W₂ (diagReal φ' * Φt.dm W₂ * diagReal φ') -
            T * ((diagReal φ' * opBinEnt (Φt.dm W₂) * diagReal φ').trace).re -
            μL * ∑ x ∈ W₂, (φ' x) ^ 2) +
          Φt.heavyLaw W₂ * (torusGradSq φ' + (T * Real.log 2 + η) * (Y'.card : ℝ) + εL * N) +
          2 * (Φt.heavyLaw W₂ *
            ((((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
                p.1 ∉ W₂ ∧ p.2 ∈ W₂ ∩ Y' ∧ torusAdj p.1 p.2).card : ℝ) +
              (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
                p.1 ∈ Y' ∧ p.2 ∈ W₂ ∧ p.2 ∉ Y' ∧ torusAdj p.1 p.2).card : ℝ))) := fun W₂ => by ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Φt.heavyLaw_sum, one_mul]
      ring
    have hlocalFe_eq : localFe d L U T μ μL φ f =
        (∑ W₁, f.heavyLaw W₁ * (elecEnergy U μ W₁ (diagReal φ * f.dm W₁ * diagReal φ) -
          T * ((diagReal φ * opBinEnt (f.dm W₁) * diagReal φ).trace).re -
          μL * ∑ x ∈ W₁, (φ x) ^ 2)) -
        T * shannonEnt (marginalLaw f.heavyLaw (Finset.univ.filter fun x => φ x ≠ 0)) := rfl
    have hFreeΞ : freeEnergyFunc d L U T μ μL Ξ =
        (∑ W, Ξ.heavyLaw W * (elecEnergy U μ W (Ξ.dm W) - T * trBinEnt (Ξ.dm W) - μL * (W.card : ℝ))) -
        T * shannonEnt Ξ.heavyLaw := rfl
    have hShan_T : -T * shannonEnt PX ≤
        -T * shannonEnt (marginalLaw f.heavyLaw (Finset.univ.filter fun x => φ x ≠ 0)) +
        T * Real.log 2 * (Y.card : ℝ) := by nlinarith [hShan_f]
    have hEψ_le : Eψ ≤ -freePressureL d L T μ * (∑ x : Torus d L, (ψ x) ^ 2) + torusGradSq ψ := hLayer_gas
    rw [hFreeΞ, hlocalFe_eq, hShan]
    linarith [hSumW, hSumE1, hSumE2, hEψ_le, hShan_T]
  -- Step 2: Average over t : Torus d L
  have hAvg_elec := elecEnergy_diagReal_avg_t_le U μ φ' Φ
  have hAvg_opEnt : (∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
        ((diagReal φ' * opBinEnt ((translateState Φ t).dm W₂) * diagReal φ').trace).re) / N =
      ((∑ x : Torus d L, (φ' x) ^ 2) / N) * (∑ W₀, Φ.heavyLaw W₀ * trBinEnt (Φ.dm W₀)) := by
    rw [sum_translate_heavy]
    have hIn : ∀ W₀ : Finset (Torus d L), ∑ t : Torus d L,
          ((diagReal φ' * opBinEnt ((translateState Φ t).dm (W₀.image (· + t))) * diagReal φ').trace).re =
        (∑ x : Torus d L, (φ' x) ^ 2) * trBinEnt (Φ.dm W₀) := by
      intro W₀
      have hW0 : ∀ t : Torus d L, (translateState Φ t).dm (W₀.image (· + t)) =
          translateMatrix t (Φ.dm W₀) := fun t => by
        have h : (W₀.image (· + t)).image (· - t) = W₀ := by ext x; simp [sub_eq_add_neg]
        dsimp only [translateState]; rw [h]
      simp_rw [hW0, opBinEnt_translateMatrix, diagReal_mul_trace_re, translateMatrix]
      rw [sum_translate_site (fun x => (φ' x) ^ 2) (fun u => (opBinEnt (Φ.dm W₀) u u).re)]
      simp [trBinEnt, Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    simp_rw [hIn]
    have : ∑ W₀, Φ.heavyLaw W₀ * ((∑ x : Torus d L, (φ' x) ^ 2) * trBinEnt (Φ.dm W₀)) =
        (∑ x : Torus d L, (φ' x) ^ 2) * ∑ W₀, Φ.heavyLaw W₀ * trBinEnt (Φ.dm W₀) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun W₀ _ => by ring
    rw [this, mul_div_right_comm]
  have hAvg_card : (∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
        (∑ x ∈ W₂, (φ' x) ^ 2)) / N =
      ((∑ x : Torus d L, (φ' x) ^ 2) / N) * (∑ W₀, Φ.heavyLaw W₀ * (W₀.card : ℝ)) := by
    rw [sum_translate_heavy]
    have hIn : ∀ W₀ : Finset (Torus d L), ∑ t : Torus d L, (∑ x ∈ W₀.image (· + t), (φ' x) ^ 2) =
        (∑ x : Torus d L, (φ' x) ^ 2) * (W₀.card : ℝ) := by
      intro W₀
      have hSite : ∀ t, ∑ x ∈ W₀.image (· + t), (φ' x) ^ 2 =
          ∑ x : Torus d L, (φ' x) ^ 2 * (if x - t ∈ W₀ then (1 : ℝ) else 0) := by
        intro t
        rw [← Finset.sum_subset (Finset.subset_univ (W₀.image (· + t)))]
        · refine Finset.sum_congr rfl fun x hx => ?_
          have hxm : x - t ∈ W₀ := by rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩; simpa using hy
          simp [hxm]
        · intro x _ hx
          have hxm : x - t ∉ W₀ := fun h => hx (Finset.mem_image.mpr ⟨x - t, h, sub_add_cancel x t⟩)
          simp [hxm]
      simp_rw [hSite]
      rw [sum_translate_site (fun x => (φ' x) ^ 2) (fun u => if u ∈ W₀ then (1 : ℝ) else 0)]
      simp [Finset.sum_ite]
    simp_rw [hIn]
    have : ∑ W₀, Φ.heavyLaw W₀ * ((∑ x : Torus d L, (φ' x) ^ 2) * (W₀.card : ℝ)) =
        (∑ x : Torus d L, (φ' x) ^ 2) * ∑ W₀, Φ.heavyLaw W₀ * (W₀.card : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun W₀ _ => by ring
    rw [this, mul_div_right_comm]
  have hAvg_shan : ((∑ x : Torus d L, (φ' x) ^ 2) / N) * shannonEnt Φ.heavyLaw -
        (Y'.card : ℝ) * Real.log 2 ≤
      (∑ t : Torus d L, shannonEnt (marginalLaw (translateState Φ t).heavyLaw X')) / N := by
    have hsh : ((X'.card : ℝ) / N) * shannonEnt Φ.heavyLaw ≤
        (∑ t : Torus d L, shannonEnt (marginalLaw (translateState Φ t).heavyLaw X')) / N :=
      shearer_translateState Φ X'
    have hφ'_le : ∑ x : Torus d L, (φ' x) ^ 2 ≤ (X'.card : ℝ) + (Y'.card : ℝ) := by
      have h1 : ∑ x : Torus d L, (φ' x) ^ 2 = ∑ x ∈ X' ∪ Y', (φ' x) ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ (X' ∪ Y'))]
        intro x _ hx
        have h0 : φ' x = 0 := by
          by_contra hne
          exact hx (hsupp_φ' ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
        simp [h0]
      rw [h1, Finset.sum_union hdisj_X'Y']
      refine add_le_add ?_ ?_
      · calc ∑ x ∈ X', (φ' x) ^ 2 ≤ ∑ _x ∈ X', (1 : ℝ) := Finset.sum_le_sum fun x _ => by
              obtain ⟨h1, h2⟩ := Set.mem_Icc.mp (hφ'_Icc x); nlinarith
          _ = (X'.card : ℝ) := by simp
      · calc ∑ x ∈ Y', (φ' x) ^ 2 ≤ ∑ _x ∈ Y', (1 : ℝ) := Finset.sum_le_sum fun x _ => by
              obtain ⟨h1, h2⟩ := Set.mem_Icc.mp (hφ'_Icc x); nlinarith
          _ = (Y'.card : ℝ) := by simp
    have hEnt_bd := shannonEnt_bounds Φ.heavyLaw Φ.heavyLaw_nonneg Φ.heavyLaw_sum Finset.univ
    rw [marginalLaw_univ, card_univ_torus] at hEnt_bd
    have hEnt_le : shannonEnt Φ.heavyLaw ≤ N * Real.log 2 := hEnt_bd.2
    have h1 : ((∑ x : Torus d L, (φ' x) ^ 2) / N - (X'.card : ℝ) / N) * shannonEnt Φ.heavyLaw ≤
        ((Y'.card : ℝ) / N) * (N * Real.log 2) := by
      have hle : (∑ x : Torus d L, (φ' x) ^ 2) / N - (X'.card : ℝ) / N ≤ (Y'.card : ℝ) / N := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hN.le
      calc ((∑ x : Torus d L, (φ' x) ^ 2) / N - (X'.card : ℝ) / N) * shannonEnt Φ.heavyLaw
          ≤ ((Y'.card : ℝ) / N) * shannonEnt Φ.heavyLaw :=
            mul_le_mul_of_nonneg_right hle hEnt_bd.1
        _ ≤ ((Y'.card : ℝ) / N) * (N * Real.log 2) :=
            mul_le_mul_of_nonneg_left hEnt_le (div_nonneg (Nat.cast_nonneg _) hN.le)
    have h2 : ((Y'.card : ℝ) / N) * (N * Real.log 2) = (Y'.card : ℝ) * Real.log 2 := by
      field_simp [hN.ne']
    have h3 : ((∑ x : Torus d L, (φ' x) ^ 2) / N - (X'.card : ℝ) / N) * shannonEnt Φ.heavyLaw =
        ((∑ x : Torus d L, (φ' x) ^ 2) / N) * shannonEnt Φ.heavyLaw -
        ((X'.card : ℝ) / N) * shannonEnt Φ.heavyLaw := by ring
    linarith
  -- t-average of Φt boundary terms
  have hAvg_Φbdry1 : (∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
        (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
            p.1 ∉ W₂ ∧ p.2 ∈ W₂ ∩ Y' ∧ torusAdj p.1 p.2).card : ℝ)) / N ≤
      (6 / c_star) * η * (Y'.card : ℝ) := by
    rw [sum_translate_heavy]
    have hIn : ∀ W₀ : Finset (Torus d L), ∑ t : Torus d L, (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
          p.1 ∉ W₀.image (· + t) ∧ p.2 ∈ (W₀.image (· + t)) ∩ Y' ∧ torusAdj p.1 p.2).card : ℝ) =
        (Y'.card : ℝ) * (bdryCard W₀ : ℝ) := by
      intro W₀
      have hSite : ∀ t, (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
            p.1 ∉ W₀.image (· + t) ∧ p.2 ∈ (W₀.image (· + t)) ∩ Y' ∧ torusAdj p.1 p.2).card : ℝ) =
          ∑ x : Torus d L, (if x ∈ Y' then (1 : ℝ) else 0) *
            ∑ u : Torus d L, if u ∉ W₀ ∧ x - t ∈ W₀ ∧ torusAdj u (x - t) then (1 : ℝ) else 0 := by
        intro t
        have h1 : (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
              p.1 ∉ W₀.image (· + t) ∧ p.2 ∈ (W₀.image (· + t)) ∩ Y' ∧ torusAdj p.1 p.2).card : ℝ) =
            ∑ y : Torus d L, ∑ x : Torus d L,
              if y ∉ W₀.image (· + t) ∧ x ∈ W₀.image (· + t) ∧ x ∈ Y' ∧ torusAdj y x then (1 : ℝ) else 0 := by
          rw [← Finset.sum_product', Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext p; simp [Finset.product_eq_sprod, and_assoc]
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hxY : x ∈ Y'
        · simp only [hxY, ↓reduceIte, one_mul]
          rw [← Equiv.sum_comp (Equiv.addRight t)]
          refine Finset.sum_congr rfl fun u _ => ?_
          have h1u : u + t ∈ W₀.image (· + t) ↔ u ∈ W₀ := by
            constructor
            · intro h; rcases Finset.mem_image.mp h with ⟨z, hz, heq⟩; exact add_right_cancel heq ▸ hz
            · intro h; exact Finset.mem_image_of_mem _ h
          have h1x : x ∈ W₀.image (· + t) ↔ x - t ∈ W₀ := by
            constructor
            · intro h; rcases Finset.mem_image.mp h with ⟨z, hz, rfl⟩; simpa using hz
            · intro h; exact Finset.mem_image.mpr ⟨x - t, h, sub_add_cancel x t⟩
          have hadj : torusAdj (u + t) x ↔ torusAdj u (x - t) := by
            simpa [sub_add_cancel] using torusAdj_add_iff u (x - t) t
          simp only [Equiv.coe_addRight, h1u, h1x, hadj, hxY, true_and]
        · simp [hxY]
      simp_rw [hSite]
      rw [sum_translate_site (fun x => if x ∈ Y' then (1 : ℝ) else 0)
        (fun z => ∑ u : Torus d L, if u ∉ W₀ ∧ z ∈ W₀ ∧ torusAdj u z then (1 : ℝ) else 0)]
      congr 1
      · simp [Finset.sum_ite]
      · rw [Finset.sum_comm, ← Finset.sum_product', Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, mul_one]
        rfl
    simp_rw [hIn]
    have hfactor : (∑ W₀, Φ.heavyLaw W₀ * ((Y'.card : ℝ) * (bdryCard W₀ : ℝ))) / N =
        ((Y'.card : ℝ) / N) * ∑ W₀, Φ.heavyLaw W₀ * (bdryCard W₀ : ℝ) := by
      have : ∑ W₀, Φ.heavyLaw W₀ * ((Y'.card : ℝ) * (bdryCard W₀ : ℝ)) =
          (Y'.card : ℝ) * ∑ W₀, Φ.heavyLaw W₀ * (bdryCard W₀ : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun W₀ _ => by ring
      rw [this, mul_div_right_comm]
    rw [hfactor]
    have hΦ_bdry' : (∑ W₀, Φ.heavyLaw W₀ * (bdryCard W₀ : ℝ)) ≤ (6 / c_star) * η * N := hΦ_bdry
    calc ((Y'.card : ℝ) / N) * ∑ W₀, Φ.heavyLaw W₀ * (bdryCard W₀ : ℝ)
        ≤ ((Y'.card : ℝ) / N) * ((6 / c_star) * η * N) :=
          mul_le_mul_of_nonneg_left hΦ_bdry' (div_nonneg (Nat.cast_nonneg _) hN.le)
      _ = (6 / c_star) * η * (Y'.card : ℝ) := by
          have hc : ∀ a b : ℝ, (a / N) * (b * N) = b * a := fun a b => by field_simp [hN.ne']
          exact hc _ _
  have hAvg_Φbdry2 : (∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
        (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
            p.1 ∈ Y' ∧ p.2 ∈ W₂ ∧ p.2 ∉ Y' ∧ torusAdj p.1 p.2).card : ℝ)) / N ≤
      24 * (d : ℝ) ^ 2 * b * ((s ^ (d - 1) : ℕ) : ℝ) * nO := by
    let P_ext := (Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
      p.1 ∈ Y' ∧ p.2 ∉ Y' ∧ torusAdj p.1 p.2
    have hEq : (∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
          (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
              p.1 ∈ Y' ∧ p.2 ∈ W₂ ∧ p.2 ∉ Y' ∧ torusAdj p.1 p.2).card : ℝ)) / N =
        (P_ext.card : ℝ) * heavyDensityFinite Φ := by
      rw [sum_translate_heavy]
      have hIn : ∀ W₀ : Finset (Torus d L), ∑ t : Torus d L, (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
            p.1 ∈ Y' ∧ p.2 ∈ W₀.image (· + t) ∧ p.2 ∉ Y' ∧ torusAdj p.1 p.2).card : ℝ) =
          (P_ext.card : ℝ) * (W₀.card : ℝ) := by
        intro W₀
        have hSite : ∀ t, (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
              p.1 ∈ Y' ∧ p.2 ∈ W₀.image (· + t) ∧ p.2 ∉ Y' ∧ torusAdj p.1 p.2).card : ℝ) =
            ∑ p ∈ P_ext, if p.2 - t ∈ W₀ then (1 : ℝ) else 0 := by
          intro t
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext p
          have hiff : p.2 ∈ W₀.image (· + t) ↔ p.2 - t ∈ W₀ := by
            constructor
            · intro h; rcases Finset.mem_image.mp h with ⟨y, hy, heq⟩; rw [← heq]; simpa using hy
            · intro h; exact Finset.mem_image.mpr ⟨p.2 - t, h, sub_add_cancel p.2 t⟩
          simp only [P_ext, Finset.mem_filter, hiff]; tauto
        simp_rw [hSite]
        rw [Finset.sum_comm]
        have h1 : ∀ p ∈ P_ext, ∑ t : Torus d L, (if p.2 - t ∈ W₀ then (1 : ℝ) else 0) = (W₀.card : ℝ) := by
          intro p _
          exact (Equiv.sum_comp (Equiv.subLeft p.2) (fun z => if z ∈ W₀ then (1 : ℝ) else 0)).trans
            (by simp [Finset.sum_ite])
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      simp_rw [hIn]
      unfold heavyDensityFinite
      dsimp only [N]
      have : ∑ W₀, Φ.heavyLaw W₀ * ((P_ext.card : ℝ) * (W₀.card : ℝ)) =
          (P_ext.card : ℝ) * ∑ W₀, Φ.heavyLaw W₀ * (W₀.card : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun W₀ _ => by ring
      rw [this, mul_div_assoc]
    have hP_card : (P_ext.card : ℝ) ≤ 6 * (d : ℝ) ^ 2 * ((s ^ (d - 1) : ℕ) : ℝ) * nO := by
      let B0 := (Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
        p.1 ∈ Y' ∧ distToComp Oτ p.2 = 0 ∧ torusAdj p.1 p.2
      let Bw := (Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
        p.1 ∈ Y' ∧ distToComp Oτ p.2 = w ∧ torusAdj p.1 p.2
      have hsub : P_ext ⊆ B0 ∪ Bw := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hmem, hp1Y', hp2nY', hadj⟩
        simp only [Y', Finset.mem_filter, Finset.mem_univ, true_and] at hp1Y' hp2nY'
        have h1 := distToComp_adj_le Oτ hadj
        have h2 := distToComp_adj_le Oτ (torusAdj_symm hadj)
        by_cases h0 : distToComp Oτ p.2 = 0
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, by simp [Y', hp1Y'], h0, hadj⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, by simp [Y', hp1Y'], by omega, hadj⟩)
      have hB0_le : B0.card ≤ bdryCard Oτ := by
        refine Finset.card_le_card_of_injOn (fun p => (p.2, p.1)) ?_ (fun p₁ _ p₂ _ h => by
          simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
        intro p hp
        simp only [Finset.mem_coe, B0, Finset.mem_filter] at hp
        rcases hp with ⟨_, hp1Y', h0, hadj⟩
        have hp2_not : p.2 ∉ Oτ := (distToComp_eq_zero_iff hU p.2).mp h0
        have hp1_in : p.1 ∈ Oτ := by
          by_contra hnot
          have h1 := (distToComp_eq_zero_iff hU p.1).mpr hnot
          simp only [Y', Finset.mem_filter, Finset.mem_univ, true_and] at hp1Y'
          dsimp only [Oτ, O] at hp1Y' h1; omega
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hp2_not, hp1_in, torusAdj_symm hadj⟩)
      have hBw_le : Bw.card ≤ 2 * d * (Finset.univ.filter fun y : Torus d L => distToComp Oτ y = w).card := by
        let Sw := Finset.univ.filter fun y : Torus d L => distToComp Oτ y = w
        let Cover := Sw.biUnion fun y => (Finset.univ.filter fun x => torusAdj y x).image fun x => (x, y)
        have hsubw : Bw ⊆ Cover := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨_, _, hw_eq, hadj⟩
          exact Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_eq⟩,
            Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, torusAdj_symm hadj⟩, rfl⟩⟩
        calc Bw.card ≤ Cover.card := Finset.card_le_card hsubw
          _ ≤ ∑ y ∈ Sw, ((Finset.univ.filter fun x => torusAdj y x).image fun x => (x, y)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _y ∈ Sw, (2 * d) := Finset.sum_le_sum fun y _ =>
              Finset.card_image_le.trans (card_torusAdj_le y)
          _ = 2 * d * Sw.card := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
      have hB0_bd : B0.card ≤ 4 * d * s ^ (d - 1) * QO.card := by
        have := bdryCard_unionCubes_le hs hdiv h3s Ocubes
        rw [← bdryCard_translate O τ] at this
        exact hB0_le.trans this
      have hBw_bd : Bw.card ≤ 4 * d * d * s ^ (d - 1) * QO.card := by
        have h1 := card_distToComp_eq hs hdiv h3s hw (by omega : 2 * w < s) Ocubes τ
        calc Bw.card ≤ 2 * d * (2 * d * s ^ (d - 1) * QO.card) :=
              hBw_le.trans (Nat.mul_le_mul_left _ h1)
          _ = 4 * d * d * s ^ (d - 1) * QO.card := by ring
      have htot_nat : P_ext.card ≤ 4 * d * s ^ (d - 1) * QO.card + 4 * d * d * s ^ (d - 1) * QO.card :=
        ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (Nat.add_le_add hB0_bd hBw_bd)
      have hcast : (P_ext.card : ℝ) ≤
          ((4 * d * s ^ (d - 1) * QO.card + 4 * d * d * s ^ (d - 1) * QO.card : ℕ) : ℝ) := by
        exact_mod_cast htot_nat
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hnn : 0 ≤ ((s ^ (d - 1) : ℕ) : ℝ) * nO := by positivity
      dsimp only [nO]
      nlinarith
    rw [hEq]
    have hg0 : 0 ≤ heavyDensityFinite Φ := (heavyDensityFinite_mem_Icc Φ).1
    calc (P_ext.card : ℝ) * heavyDensityFinite Φ
        ≤ (6 * (d : ℝ) ^ 2 * ((s ^ (d - 1) : ℕ) : ℝ) * nO) * (4 * b) :=
          mul_le_mul hP_card hΦ_g hg0 (by positivity)
      _ = 24 * (d : ℝ) ^ 2 * b * ((s ^ (d - 1) : ℕ) : ℝ) * nO := by ring
  -- Cardinality bounds for Y, Y', and gradients
  have hY'_card : (Y'.card : ℝ) ≤ 2 * (d : ℝ) * (w : ℝ) * ((s ^ (d - 1) : ℕ) : ℝ) * nO := by
    have hsub : Y' ⊆ Finset.univ.filter fun x : Torus d L => 0 < distToComp Oτ x ∧ distToComp Oτ x ≤ w := by
      intro x hx; simp only [Y', Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega
    have h1 := (Finset.card_le_card hsub).trans (card_distToComp_le hs hdiv h3s (by omega : w ≤ s) Ocubes τ)
    have hcast : (Y'.card : ℝ) ≤ ((2 * d * w * s ^ (d - 1) * QO.card : ℕ) : ℝ) := by exact_mod_cast h1
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hcast
    dsimp only [nO]; linarith
  have hYY'_card : (Y.card : ℝ) + (Y'.card : ℝ) ≤ 4 * (d : ℝ) * (w : ℝ) * ((s ^ (d - 1) : ℕ) : ℝ) * nO := by
    have hsub : Y ∪ Y' ⊆ Finset.univ.filter fun x : Torus d L => 0 < distToComp Oτ x ∧ distToComp Oτ x ≤ 2 * w := by
      intro x hx
      simp only [Finset.mem_union, Y, Y', Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with h | h <;> omega
    have h1 : Y.card + Y'.card ≤ 2 * d * (2 * w) * s ^ (d - 1) * QO.card := by
      rw [← Finset.card_union_of_disjoint hdisj_YY']
      exact (Finset.card_le_card hsub).trans (card_distToComp_le hs hdiv h3s (by omega : 2 * w ≤ s) Ocubes τ)
    have hcast : ((Y.card + Y'.card : ℕ) : ℝ) ≤ ((2 * d * (2 * w) * s ^ (d - 1) * QO.card : ℕ) : ℝ) := by
      exact_mod_cast h1
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast
    dsimp only [nO]; linarith
  have hGrads := gasCutoffs_gradSq_le hs hdiv h3s hw h8w Ocubes τ
  -- Combine all t-averages
  have hSum_t := div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.univ) fun t _ => hper_t t) hN.le
  have hConst : ∀ c : ℝ, (∑ _t : Torus d L, c) / N = c := fun c => by
    rw [Finset.sum_const, card_univ_torus, nsmul_eq_mul, mul_div_cancel_left₀ _ hN.ne']
  have hFreePhi : freeEnergyFunc d L U T μ μL Φ =
      (∑ W₀, Φ.heavyLaw W₀ * elecEnergy U μ W₀ (Φ.dm W₀)) -
      T * (∑ W₀, Φ.heavyLaw W₀ * trBinEnt (Φ.dm W₀)) -
      μL * (∑ W₀, Φ.heavyLaw W₀ * (W₀.card : ℝ)) -
      T * shannonEnt Φ.heavyLaw := by
    simp only [freeEnergyFunc, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun W₀ _ => by ring
    · refine Finset.sum_congr rfl fun W₀ _ => by ring
  have hSplit_t :
      (∑ t : Torus d L, (localFe d L U T μ μL φ f +
        (∑ W₂, (translateState Φ t).heavyLaw W₂ *
          (elecEnergy U μ W₂ (diagReal φ' * (translateState Φ t).dm W₂ * diagReal φ') -
            T * ((diagReal φ' * opBinEnt ((translateState Φ t).dm W₂) * diagReal φ').trace).re -
            μL * ∑ x ∈ W₂, (φ' x) ^ 2)) -
        T * shannonEnt (marginalLaw (translateState Φ t).heavyLaw X') -
        freePressureL d L T μ * (∑ x : Torus d L, (ψ x) ^ 2) +
        (torusGradSq φ + torusGradSq ψ + torusGradSq φ') +
        (2 * T * Real.log 2 + η) * (Y.card : ℝ) + (T * Real.log 2 + η) * (Y'.card : ℝ) +
        2 * εL * N +
        2 * ∑ W₁, f.heavyLaw W₁ *
          ((((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
              p.1 ∉ W₁ ∧ p.2 ∈ W₁ ∩ Y ∧ torusAdj p.1 p.2).card : ℝ) +
            2 * (d : ℝ) * (((W₁.filter fun x => distToComp Oτ x = 2 * w).card : ℝ) +
              ((W₁.filter fun x => distToComp Oτ x = w).card : ℝ))) +
        2 * ∑ W₂, (translateState Φ t).heavyLaw W₂ *
          ((((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
              p.1 ∉ W₂ ∧ p.2 ∈ W₂ ∩ Y' ∧ torusAdj p.1 p.2).card : ℝ) +
            (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
              p.1 ∈ Y' ∧ p.2 ∈ W₂ ∧ p.2 ∉ Y' ∧ torusAdj p.1 p.2).card : ℝ)))) / N =
      localFe d L U T μ μL φ f +
      (∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
        elecEnergy U μ W₂ (diagReal φ' * (translateState Φ t).dm W₂ * diagReal φ')) / N -
      T * ((∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
        ((diagReal φ' * opBinEnt ((translateState Φ t).dm W₂) * diagReal φ').trace).re) / N) -
      μL * ((∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ * (∑ x ∈ W₂, (φ' x) ^ 2)) / N) -
      T * ((∑ t : Torus d L, shannonEnt (marginalLaw (translateState Φ t).heavyLaw X')) / N) -
      freePressureL d L T μ * (∑ x : Torus d L, (ψ x) ^ 2) +
      (torusGradSq φ + torusGradSq ψ + torusGradSq φ') +
      (2 * T * Real.log 2 + η) * (Y.card : ℝ) + (T * Real.log 2 + η) * (Y'.card : ℝ) +
      2 * εL * N +
      2 * ∑ W₁, f.heavyLaw W₁ *
        ((((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
            p.1 ∉ W₁ ∧ p.2 ∈ W₁ ∩ Y ∧ torusAdj p.1 p.2).card : ℝ) +
          2 * (d : ℝ) * (((W₁.filter fun x => distToComp Oτ x = 2 * w).card : ℝ) +
            ((W₁.filter fun x => distToComp Oτ x = w).card : ℝ))) +
      2 * ((∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
        (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
            p.1 ∉ W₂ ∧ p.2 ∈ W₂ ∩ Y' ∧ torusAdj p.1 p.2).card : ℝ)) / N) +
      2 * ((∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
        (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
            p.1 ∈ Y' ∧ p.2 ∈ W₂ ∧ p.2 ∉ Y' ∧ torusAdj p.1 p.2).card : ℝ)) / N) := by
    have hIn1 : ∀ t, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
          (elecEnergy U μ W₂ (diagReal φ' * (translateState Φ t).dm W₂ * diagReal φ') -
            T * ((diagReal φ' * opBinEnt ((translateState Φ t).dm W₂) * diagReal φ').trace).re -
            μL * ∑ x ∈ W₂, (φ' x) ^ 2) =
        (∑ W₂, (translateState Φ t).heavyLaw W₂ *
          elecEnergy U μ W₂ (diagReal φ' * (translateState Φ t).dm W₂ * diagReal φ')) -
        T * (∑ W₂, (translateState Φ t).heavyLaw W₂ *
          ((diagReal φ' * opBinEnt ((translateState Φ t).dm W₂) * diagReal φ').trace).re) -
        μL * (∑ W₂, (translateState Φ t).heavyLaw W₂ * (∑ x ∈ W₂, (φ' x) ^ 2)) := by
      intro t
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun W₂ _ => by ring
      · refine Finset.sum_congr rfl fun W₂ _ => by ring
    have hIn2 : ∀ t, 2 * ∑ W₂, (translateState Φ t).heavyLaw W₂ *
          ((((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
              p.1 ∉ W₂ ∧ p.2 ∈ W₂ ∩ Y' ∧ torusAdj p.1 p.2).card : ℝ) +
            (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
              p.1 ∈ Y' ∧ p.2 ∈ W₂ ∧ p.2 ∉ Y' ∧ torusAdj p.1 p.2).card : ℝ)) =
        2 * (∑ W₂, (translateState Φ t).heavyLaw W₂ *
          (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
              p.1 ∉ W₂ ∧ p.2 ∈ W₂ ∩ Y' ∧ torusAdj p.1 p.2).card : ℝ)) +
        2 * (∑ W₂, (translateState Φ t).heavyLaw W₂ *
          (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
              p.1 ∈ Y' ∧ p.2 ∈ W₂ ∧ p.2 ∉ Y' ∧ torusAdj p.1 p.2).card : ℝ)) := by
      intro t; simp only [mul_add, Finset.sum_add_distrib]
    simp_rw [hIn1, hIn2]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, add_div, sub_div,
      hConst, mul_div_assoc]
    ring
  rw [hSplit_t, hAvg_opEnt, hAvg_card] at hSum_t
  have hPhi_mul : ((∑ x : Torus d L, (φ' x) ^ 2) / N) * freeEnergyFunc d L U T μ μL Φ =
      ((∑ x : Torus d L, (φ' x) ^ 2) / N) * (∑ W₀, Φ.heavyLaw W₀ * elecEnergy U μ W₀ (Φ.dm W₀)) -
      T * (((∑ x : Torus d L, (φ' x) ^ 2) / N) * (∑ W₀, Φ.heavyLaw W₀ * trBinEnt (Φ.dm W₀))) -
      μL * (((∑ x : Torus d L, (φ' x) ^ 2) / N) * (∑ W₀, Φ.heavyLaw W₀ * (W₀.card : ℝ))) -
      T * (((∑ x : Torus d L, (φ' x) ^ 2) / N) * shannonEnt Φ.heavyLaw) := by
    rw [hFreePhi]; ring
  have hAvg_elec' : (∑ t : Torus d L, ∑ W₂, (translateState Φ t).heavyLaw W₂ *
        elecEnergy U μ W₂ (diagReal φ' * (translateState Φ t).dm W₂ * diagReal φ')) / N ≤
      ((∑ x : Torus d L, (φ' x) ^ 2) / N) * (∑ W₀, Φ.heavyLaw W₀ * elecEnergy U μ W₀ (Φ.dm W₀)) +
      torusGradSq φ' := hAvg_elec
  have hGrad_tot : torusGradSq φ + torusGradSq ψ + torusGradSq φ' + torusGradSq φ' ≤
      128 * (d : ℝ) ^ 2 / (w : ℝ) * ((s ^ (d - 1) : ℕ) : ℝ) * nO := by
    dsimp only [φ, φ', ψ, nO, O, QO] at *
    have h128 : 4 * (32 * (d : ℝ) ^ 2 / (w : ℝ) * ((s ^ (d - 1) : ℕ) : ℝ) *
          ((boundaryCubes Ocubes).card : ℝ)) =
        128 * (d : ℝ) ^ 2 / (w : ℝ) * ((s ^ (d - 1) : ℕ) : ℝ) *
          ((boundaryCubes Ocubes).card : ℝ) := by ring
    linarith [hGrads.1, hGrads.2.1, hGrads.2.2, h128]
  have hYY'_err : (2 * T * Real.log 2 + η) * ((Y.card : ℝ) + (Y'.card : ℝ)) ≤
      8 * (d : ℝ) * (w : ℝ) * η * ((s ^ (d - 1) : ℕ) : ℝ) * nO := by
    have hcoef : 2 * T * Real.log 2 + η ≤ 2 * η := by nlinarith
    have h1 := mul_le_mul hcoef hYY'_card (by positivity) (by positivity)
    have h2 : (2 * η) * (4 * (d : ℝ) * (w : ℝ) * ((s ^ (d - 1) : ℕ) : ℝ) * nO) =
        8 * (d : ℝ) * (w : ℝ) * η * ((s ^ (d - 1) : ℕ) : ℝ) * nO := by ring
    linarith
  have hYY'_alg : (2 * T * Real.log 2 + η) * (Y.card : ℝ) + (T * Real.log 2 + η) * (Y'.card : ℝ) +
      T * Real.log 2 * (Y'.card : ℝ) =
      (2 * T * Real.log 2 + η) * ((Y.card : ℝ) + (Y'.card : ℝ)) := by ring
  have hBdry1_err : 2 * ((6 / c_star) * η * (Y'.card : ℝ)) ≤
      (24 * (d : ℝ) / c_star) * (w : ℝ) * η * ((s ^ (d - 1) : ℕ) : ℝ) * nO := by
    have h1 := mul_le_mul_of_nonneg_left hY'_card (by positivity : (0 : ℝ) ≤ 2 * ((6 / c_star) * η))
    have h2 : 2 * ((6 / c_star) * η) * (2 * (d : ℝ) * (w : ℝ) * ((s ^ (d - 1) : ℕ) : ℝ) * nO) =
        (24 * (d : ℝ) / c_star) * (w : ℝ) * η * ((s ^ (d - 1) : ℕ) : ℝ) * nO := by ring
    linarith
  have hT_shan : -T * ((∑ t : Torus d L, shannonEnt (marginalLaw (translateState Φ t).heavyLaw X')) / N) ≤
      -T * (((∑ x : Torus d L, (φ' x) ^ 2) / N) * shannonEnt Φ.heavyLaw) +
      T * Real.log 2 * (Y'.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hAvg_shan hT.le
    have h2 : T * (((∑ x : Torus d L, (φ' x) ^ 2) / N) * shannonEnt Φ.heavyLaw -
        (Y'.card : ℝ) * Real.log 2) =
        T * (((∑ x : Torus d L, (φ' x) ^ 2) / N) * shannonEnt Φ.heavyLaw) -
        T * Real.log 2 * (Y'.card : ℝ) := by ring
    linarith
  have hFinal_alg :
      (128 * (d : ℝ) ^ 2 / (w : ℝ) + 48 * (d : ℝ) ^ 2 * b +
        (8 * (d : ℝ) + 24 * (d : ℝ) / c_star) * (w : ℝ) * η) *
        ((s ^ (d - 1) : ℕ) : ℝ) * nO =
      128 * (d : ℝ) ^ 2 / (w : ℝ) * ((s ^ (d - 1) : ℕ) : ℝ) * nO +
      48 * (d : ℝ) ^ 2 * b * ((s ^ (d - 1) : ℕ) : ℝ) * nO +
      8 * (d : ℝ) * (w : ℝ) * η * ((s ^ (d - 1) : ℕ) : ℝ) * nO +
      (24 * (d : ℝ) / c_star) * (w : ℝ) * η * ((s ^ (d - 1) : ℕ) : ℝ) * nO := by ring
  rw [hPhi_mul, hFinal_alg]
  linarith [hSum_t, hAvg_elec', hT_shan, hAvg_Φbdry1, hAvg_Φbdry2, hGrad_tot, hYY'_err, hYY'_alg, hBdry1_err]

set_option maxHeartbeats 1600000 in
/-- **Proposition 4.1 (Regions with many electrons).** Given `MatrixEntropyInput d`, `d ≥ 2`,
    compact `K ⊆ (-2d, 2d)`, under the Section 4 parameter hypotheses and coexistence `μ_L`,
    every union of cubes `O` and state `f` satisfy the random-shift electron-rich lower bound
    with boundary price `p_e` and uniform `err L → 0`. -/
theorem proposition_4_1 (d : ℕ) (hd : 2 ≤ d) (K : Set ℝ) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ)))
    (hEnt : MatrixEntropyInput d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ μ ∈ K, ∀ (U : Repulsion), U.ge C →
        ∀ (b η T : ℝ) (w s : ℕ),
          0 < b → b ≤ 1 / 16 → 1 ≤ w → 8 * w ≤ s →
          0 < η → η ≤ b / (4 * (s : ℝ)) → (s : ℝ) * η ≤ b → 0 < T → T ≤ η / 8 →
          ∃ (L₀ : ℕ) (err : ℕ → ℝ), 3 * s ≤ L₀ ∧ Filter.Tendsto err Filter.atTop (nhds 0) ∧
            ∀ (L : ℕ) [NeZero L] [NeZero (L / s)], L₀ ≤ L → s ∣ L →
              ∀ (μL : ℝ),
                |μL - freePressureZero d μ| ≤ η →
                phiE d L U T μ μL b s = phiH d L U T μ μL b s →
                ∀ (Ocubes : Finset (Torus d (L / s))) (f : State d L U),
                  let O := unionCubes L s Ocubes
                  let QO := boundaryCubes Ocubes
                  let nO : ℝ := (QO.card : ℝ)
                  let shifts := shiftVectors d L s
                  let avgFe : ℝ :=
                    (∑ τ ∈ shifts, localFe d L U T μ μL (gasPhi O w τ) f) / (shifts.card : ℝ)
                  let avgW : ℝ :=
                    (∑ τ ∈ shifts, ∑ W : Finset (Torus d L),
                      f.heavyLaw W * ∑ x ∈ W, (gasPhi O w τ x) ^ 2) / (shifts.card : ℝ)
                  let avgVol : ℝ :=
                    (∑ τ ∈ shifts, ∑ x : Torus d L, (gasPhi O w τ x) ^ 2) / (shifts.card : ℝ)
                  let pe : ℝ :=
                    C * ((1 : ℝ) / (w : ℝ) + b + (w : ℝ) * η) * ((s ^ (d - 1) : ℕ) : ℝ) * nO +
                      (C / (s : ℝ)) * ∑ q ∈ QO, ∑ W : Finset (Torus d L), f.heavyLaw W *
                        ((w : ℝ) * (bdryCardTouching W (cubeSites L s q) : ℝ) +
                          ((W ∩ cubeSites L s q).card : ℝ))
                  phiE d L U T μ μL b s * avgVol - pe - err L * ((L ^ d : ℕ) : ℝ) ≤
                    avgFe + ((1 : ℝ) / (s : ℝ)) * max 0 (avgW - 3 * b * avgVol) := by
  obtain ⟨c_star, U_min, hc_pos, hUmin6, hCoex⟩ := coexistence_minimizers d hd K hK_comp hK_sub
  let C : ℝ := max U_min (max (16 * (d : ℝ))
    (128 * (d : ℝ) ^ 2 + 24 * (d : ℝ) + 24 * (d : ℝ) / c_star))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : (0 : ℝ) < 16 * (d : ℝ))
    (le_trans (le_max_left _ _) (le_max_right _ _))
  refine ⟨C, hC_pos, ?_⟩
  intro μ hμ U hU b η T w s hb hb16 hw h8w hη hηb _ hT hTη
  have hs : 1 ≤ s := by omega
  have hU_min : U.ge U_min := by
    cases U with
    | finite u => exact le_trans (le_max_left _ _) hU
    | infinite => trivial
  have hU16 : U.ge (16 * (d : ℝ)) := by
    cases U with
    | finite u => exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hU
    | infinite => trivial
  obtain ⟨L₀, h3sL0, hCoexL⟩ := hCoex μ hμ U hU_min b η T s hb hb16 hs hη hηb hT hTη
  let err : ℕ → ℝ := fun L =>
    if h : 3 ≤ L then
      letI : NeZero L := neZeroOfThreeLe h
      3 * max 0 (freePressureZero d μ - freePressureL d L T μ)
    else 0
  have herr_nn : ∀ L : ℕ, 0 ≤ err L := fun L => by
    dsimp only [err]
    split_ifs
    · exact mul_nonneg (by norm_num) (le_max_left _ _)
    · exact le_rfl
  have herr_tendsto : Filter.Tendsto err Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hfp := freePressureL_bounds d hd K hK_comp hK_sub (ε / 6) (by linarith)
    rw [Filter.eventually_atTop] at hfp
    rcases hfp with ⟨N₀, hN₀⟩
    refine ⟨max N₀ 3, fun L hL => ?_⟩
    have hL3 : 3 ≤ L := le_trans (le_max_right _ _) hL
    have hLN : N₀ ≤ L := le_trans (le_max_left _ _) hL
    letI : NeZero L := neZeroOfThreeLe hL3
    have hbd := (hN₀ L hLN hL3 μ hμ T hT).1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (herr_nn L)]
    simp only [err, dif_pos hL3]
    have hmax : max 0 (freePressureZero d μ - freePressureL d L T μ) ≤ ε / 6 :=
      max_le (by linarith) (by linarith)
    linarith
  refine ⟨L₀, err, h3sL0, herr_tendsto, ?_⟩
  intro L _ _ hL hdiv μL hμL hEqPhi Ocubes f O QO nO shifts avgFe avgW avgVol pe
  have hL3 : 3 ≤ L := by omega
  have h3s : 3 * s ≤ L := le_trans h3sL0 hL
  have hN : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := torus_card_pos d L
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  have hSh_card : shifts.card = s ^ d := shiftVectors_card (by omega)
  have hSh_pos : (0 : ℝ) < (shifts.card : ℝ) := by
    rw [hSh_card]; exact_mod_cast pow_pos (by omega : 0 < s) d
  have hpe_nn : 0 ≤ pe := by
    dsimp only [pe]
    refine add_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ =>
      Finset.sum_nonneg fun W _ => mul_nonneg (f.heavyLaw_nonneg W) (by positivity)))
  by_cases hUniv : Ocubes = Finset.univ
  · -- Case Ocubes = univ
    have hO_univ : O = Finset.univ := by simp only [O, hUniv]; exact unionCubes_univ hs hdiv
    have hImg_univ : ∀ τ : Torus d L, O.image (· + τ) = Finset.univ := fun τ => by
      rw [hO_univ]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨x - τ, sub_add_cancel x τ⟩
    have hPhi1 : ∀ τ : Torus d L, gasPhi O w τ = fun _ => 1 := fun τ => by
      funext x; simp [gasPhi, hImg_univ τ]
    have hLocal : ∀ τ : Torus d L,
        localFe d L U T μ μL (gasPhi O w τ) f = freeEnergyFunc d L U T μ μL f := by
      intro τ
      rw [hPhi1 τ]
      have hsupp : (Finset.univ.filter fun x : Torus d L => (1 : ℝ) ≠ 0) = Finset.univ := by
        ext x; simp
      simp only [localFe, hsupp, diagReal_one, one_mul, mul_one, one_pow, Finset.sum_const,
        nsmul_eq_mul, mul_one, marginalLaw_univ, freeEnergyFunc, trBinEnt]
    have hAvgFe : avgFe = freeEnergyFunc d L U T μ μL f := by
      simp only [avgFe, hLocal, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hSh_pos.ne']
    have hAvgVol : avgVol = ((L ^ d : ℕ) : ℝ) := by
      simp only [avgVol, hPhi1, one_pow, Finset.sum_const, card_univ_torus, nsmul_eq_mul,
        mul_one, mul_div_cancel_left₀ _ hSh_pos.ne']
    have hAvgW : avgW = ((L ^ d : ℕ) : ℝ) * heavyDensityFinite f := by
      simp only [avgW, hPhi1, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
        mul_div_cancel_left₀ _ hSh_pos.ne', heavyDensityFinite]
      field_simp [hN.ne']
    have hRest : avgFe + ((1 : ℝ) / (s : ℝ)) * max 0 (avgW - 3 * b * avgVol) =
        restrictedFe d L U T μ μL b s f := by
      rw [hAvgFe, hAvgW, hAvgVol]
      unfold restrictedFe
      have hfact : ((L ^ d : ℕ) : ℝ) * heavyDensityFinite f - 3 * b * ((L ^ d : ℕ) : ℝ) =
          ((L ^ d : ℕ) : ℝ) * (heavyDensityFinite f - 3 * b) := by ring
      have hmax : max 0 (((L ^ d : ℕ) : ℝ) * (heavyDensityFinite f - 3 * b)) =
          ((L ^ d : ℕ) : ℝ) * max 0 (heavyDensityFinite f - 3 * b) := by
        rw [mul_max_of_nonneg _ _ hN.le, mul_zero]
      rw [hfact, hmax]; ring
    rw [hRest, hAvgVol]
    have hle := phiE_le_restrictedFe hL3 U T hT μ μL b s f
    have herr0 : 0 ≤ err L * ((L ^ d : ℕ) : ℝ) := mul_nonneg (herr_nn L) hN.le
    linarith
  · -- Case Ocubes ≠ univ
    have hO_ne : O ≠ Finset.univ := fun h => hUniv ((unionCubes_eq_univ_iff hs hdiv Ocubes).mp h)
    have hImg_ne : ∀ τ : Torus d L, O.image (· + τ) ≠ Finset.univ := fun τ h => by
      apply hO_ne
      ext x
      simp only [Finset.mem_univ, iff_true]
      have hx : x + τ ∈ O.image (· + τ) := by rw [h]; exact Finset.mem_univ _
      rcases Finset.mem_image.mp hx with ⟨y, hy, hy_eq⟩
      exact add_right_cancel hy_eq ▸ hy
    obtain ⟨hphiE_lo, _, ⟨Φe, hΦe_min, hΦe_g, hΦe_bdry⟩, _⟩ := hCoexL L hL μL hμL hEqPhi
    -- Uniform mixture Ξ over (τ, t) ∈ shifts × Torus d L
    let ι := {τ : Torus d L // τ ∈ shifts} × Torus d L
    let p : ι → ℝ := fun _ => 1 / ((shifts.card : ℝ) * ((L ^ d : ℕ) : ℝ))
    have hp0 : ∀ i : ι, 0 ≤ p i := fun _ => by positivity
    have hp1 : ∑ i : ι, p i = 1 := by
      simp only [p, ι, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
        nsmul_eq_mul]
      rw [card_torus, Nat.cast_mul]
      field_simp [hSh_pos.ne', hN.ne']
    let S : ι → State d L U := fun i =>
      gluedStateE O w hw T μ hT hL3 i.1.1 (hImg_ne i.1.1) f Φe i.2
    let Ξ : State d L U := mixState p hp0 hp1 S
    have hPhiE_le : phiE d L U T μ μL b s * ((L ^ d : ℕ) : ℝ) ≤
        restrictedFe d L U T μ μL b s Ξ :=
      phiE_le_restrictedFe hL3 U T hT μ μL b s Ξ
    have hMix_le : freeEnergyFunc d L U T μ μL Ξ ≤
        ∑ i : ι, p i * freeEnergyFunc d L U T μ μL (S i) :=
      freeEnergyFunc_mixState_le hL3 hEnt hT μ μL p hp0 hp1 S
    let εL : ℝ := max 0 (freePressureZero d μ - freePressureL d L T μ)
    have hεL_eq : err L = 3 * εL := by
      simp only [err, dif_pos hL3, εL]
    have hAvg_fe : ∑ i : ι, p i * freeEnergyFunc d L U T μ μL (S i) ≤
        avgFe +
        (((∑ τ ∈ shifts, ∑ x : Torus d L, (gasPhiPrime O w τ x) ^ 2) / (shifts.card : ℝ)) /
          ((L ^ d : ℕ) : ℝ)) * freeEnergyFunc d L U T μ μL Φe +
        phiE d L U T μ μL b s *
          ((∑ τ ∈ shifts, ∑ x : Torus d L, (gasCutoff O w τ x) ^ 2) / (shifts.card : ℝ)) +
        pe + err L * ((L ^ d : ℕ) : ℝ) := by
      have hrewrite : ∑ i : ι, p i * freeEnergyFunc d L U T μ μL (S i) =
          (∑ τ ∈ shifts, (∑ t : Torus d L,
            freeEnergyFunc d L U T μ μL (gluedStateE O w hw T μ hT hL3 τ (hImg_ne τ) f Φe t)) /
              ((L ^ d : ℕ) : ℝ)) / (shifts.card : ℝ) := by
        rw [Fintype.sum_prod_type]
        simp only [p, S]
        rw [Finset.sum_coe_sort shifts (fun τ => ∑ t : Torus d L,
          1 / ((shifts.card : ℝ) * ((L ^ d : ℕ) : ℝ)) *
            freeEnergyFunc d L U T μ μL (gluedStateE O w hw T μ hT hL3 τ (hImg_ne τ) f Φe t))]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [← Finset.mul_sum]; ring
      rw [hrewrite]
      have hPerTau : ∀ τ ∈ shifts,
          (∑ t : Torus d L,
            freeEnergyFunc d L U T μ μL (gluedStateE O w hw T μ hT hL3 τ (hImg_ne τ) f Φe t)) /
              ((L ^ d : ℕ) : ℝ) ≤
          localFe d L U T μ μL (gasPhi O w τ) f +
          ((∑ x : Torus d L, (gasPhiPrime O w τ x) ^ 2) / ((L ^ d : ℕ) : ℝ)) *
            freeEnergyFunc d L U T μ μL Φe +
          phiE d L U T μ μL b s * (∑ x : Torus d L, (gasCutoff O w τ x) ^ 2) +
          (128 * (d : ℝ) ^ 2 / (w : ℝ) + 48 * (d : ℝ) ^ 2 * b +
            (24 * (d : ℝ) + 24 * (d : ℝ) / c_star) * (w : ℝ) * η) *
            ((s ^ (d - 1) : ℕ) : ℝ) * nO +
          3 * εL * ((L ^ d : ℕ) : ℝ) +
          2 * ∑ W : Finset (Torus d L), f.heavyLaw W *
            ((((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
                p.1 ∉ W ∧ p.2 ∈ W ∩ (Finset.univ.filter fun x =>
                  w < distToComp (O.image (· + τ)) x ∧ distToComp (O.image (· + τ)) x < 2 * w) ∧
                torusAdj p.1 p.2).card : ℝ) +
              2 * (d : ℝ) * (((W.filter fun x => distToComp (O.image (· + τ)) x = 2 * w).card : ℝ) +
                ((W.filter fun x => distToComp (O.image (· + τ)) x = w).card : ℝ))) := by
        intro τ _
        have h := freeEnergyFunc_gluedStateE_avg_t_le hd hL3 hs hdiv h3s hw h8w hEnt hU16
          hT hTη (hK_sub hμ) hμL hc_pos hb hη Ocubes τ (hImg_ne τ) f Φe hΦe_g hΦe_bdry
        -- Bound (-p_L - phiE) * ∑ ψ^2 ≤ 16 d w η s^(d-1) nO + εL * N
        have hdiff_pL : -freePressureL d L T μ - phiE d L U T μ μL b s ≤ 4 * η + εL := by
          have : freePressureZero d μ - freePressureL d L T μ ≤ εL := le_max_right _ _
          linarith
        have hψ_supp : ∑ x : Torus d L, (gasCutoff O w τ x) ^ 2 ≤
            4 * (d : ℝ) * (w : ℝ) * ((s ^ (d - 1) : ℕ) : ℝ) * nO := by
          let Sψ : Finset (Torus d L) := Finset.univ.filter fun x =>
            0 < distToComp (O.image (· + τ)) x ∧ distToComp (O.image (· + τ)) x ≤ 2 * w
          have hcard : (Sψ.card : ℝ) ≤ 4 * (d : ℝ) * (w : ℝ) * ((s ^ (d - 1) : ℕ) : ℝ) * nO := by
            have hc := card_distToComp_le hs hdiv h3s (by omega : 2 * w ≤ s) Ocubes τ
            have hcast : (Sψ.card : ℝ) ≤ ((2 * d * (2 * w) * s ^ (d - 1) * QO.card : ℕ) : ℝ) := by
              exact_mod_cast hc
            simp only [Nat.cast_mul, Nat.cast_ofNat] at hcast
            dsimp only [nO]; linarith
          calc ∑ x : Torus d L, (gasCutoff O w τ x) ^ 2
              = ∑ x ∈ Sψ, (gasCutoff O w τ x) ^ 2 := by
                rw [← Finset.sum_subset (Finset.subset_univ Sψ)]
                intro x _ hx
                simp only [Sψ, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt, not_le] at hx
                rcases hx with h0 | hhi
                · have hx' : distToComp (O.image (· + τ)) x = 0 := by omega
                  rw [gasCutoff_eq_zero_of_zero hw (hImg_ne τ) hx']; norm_num
                · have hx' : 2 * w ≤ distToComp (O.image (· + τ)) x := by omega
                  rw [gasCutoff_eq_zero_of_ge hw hx']; norm_num
            _ ≤ ∑ _x ∈ Sψ, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
                have hm := (gasCutoffs_props O w hw τ x).2.2.1
                nlinarith [hm.1, hm.2]
            _ = (Sψ.card : ℝ) := by simp
            _ ≤ _ := hcard
        have hψ_le_N : ∑ x : Torus d L, (gasCutoff O w τ x) ^ 2 ≤ ((L ^ d : ℕ) : ℝ) := by
          calc ∑ x : Torus d L, (gasCutoff O w τ x) ^ 2
              ≤ ∑ _x : Torus d L, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
                have hm := (gasCutoffs_props O w hw τ x).2.2.1
                nlinarith [hm.1, hm.2]
            _ = ((L ^ d : ℕ) : ℝ) := by simp [card_univ_torus]
        have hψ_nn : 0 ≤ ∑ x : Torus d L, (gasCutoff O w τ x) ^ 2 :=
          Finset.sum_nonneg fun x _ => sq_nonneg _
        have hLayer : -freePressureL d L T μ * (∑ x : Torus d L, (gasCutoff O w τ x) ^ 2) ≤
            phiE d L U T μ μL b s * (∑ x : Torus d L, (gasCutoff O w τ x) ^ 2) +
            16 * (d : ℝ) * (w : ℝ) * η * ((s ^ (d - 1) : ℕ) : ℝ) * nO +
            εL * ((L ^ d : ℕ) : ℝ) := by
          have h1 : (-freePressureL d L T μ - phiE d L U T μ μL b s) *
              (∑ x, (gasCutoff O w τ x) ^ 2) ≤ (4 * η + εL) * (∑ x, (gasCutoff O w τ x) ^ 2) :=
            mul_le_mul_of_nonneg_right hdiff_pL hψ_nn
          have h2 : 4 * η * (∑ x, (gasCutoff O w τ x) ^ 2) ≤
              4 * η * (4 * (d : ℝ) * (w : ℝ) * ((s ^ (d - 1) : ℕ) : ℝ) * nO) :=
            mul_le_mul_of_nonneg_left hψ_supp (by positivity)
          have h3 : εL * (∑ x, (gasCutoff O w τ x) ^ 2) ≤ εL * ((L ^ d : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hψ_le_N (le_max_left _ _)
          linarith
        linarith
      -- Average the boundary terms of W over τ ∈ shifts using Eq. (4.1)
      have hBdryAvg : (∑ τ ∈ shifts, 2 * ∑ W : Finset (Torus d L), f.heavyLaw W *
            ((((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
                p.1 ∉ W ∧ p.2 ∈ W ∩ (Finset.univ.filter fun x =>
                  w < distToComp (O.image (· + τ)) x ∧ distToComp (O.image (· + τ)) x < 2 * w) ∧
                torusAdj p.1 p.2).card : ℝ) +
              2 * (d : ℝ) * (((W.filter fun x => distToComp (O.image (· + τ)) x = 2 * w).card : ℝ) +
                ((W.filter fun x => distToComp (O.image (· + τ)) x = w).card : ℝ)))) /
            (shifts.card : ℝ) ≤
          (16 * (d : ℝ) ^ 2 / (s : ℝ)) * ∑ q ∈ QO, ∑ W : Finset (Torus d L), f.heavyLaw W *
            ((w : ℝ) * (bdryCardTouching W (cubeSites L s q) : ℝ) +
              ((W ∩ cubeSites L s q).card : ℝ)) := by
        have hs_pow : ((s ^ (d - 1) : ℕ) : ℝ) / (shifts.card : ℝ) = 1 / (s : ℝ) := by
          rw [hSh_card]
          have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel (by omega)
          have hpow : ((s ^ d : ℕ) : ℝ) = ((s ^ (d - 1) : ℕ) : ℝ) * (s : ℝ) := by
            conv_lhs => rw [← hd1, pow_succ]
            push_cast; rfl
          rw [hpow]
          have h1 : (0 : ℝ) < ((s ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < s) (d - 1)
          field_simp [h1.ne', hs_pos.ne']
        -- Swap ∑ τ and ∑ W, bound each W separately
        have hW_bdry : ∀ W : Finset (Torus d L),
            (∑ τ ∈ shifts, (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
                p.1 ∉ W ∧ p.2 ∈ W ∩ (Finset.univ.filter fun x =>
                  w < distToComp (O.image (· + τ)) x ∧ distToComp (O.image (· + τ)) x < 2 * w) ∧
                torusAdj p.1 p.2).card : ℝ)) / (shifts.card : ℝ) ≤
            (4 * (d : ℝ) * (w : ℝ) / (s : ℝ)) *
              ∑ q ∈ QO, (bdryCardTouching W (cubeSites L s q) : ℝ) := by
          intro W
          have hsum_eq : ∑ τ ∈ shifts, (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
                p.1 ∉ W ∧ p.2 ∈ W ∩ (Finset.univ.filter fun x =>
                  w < distToComp (O.image (· + τ)) x ∧ distToComp (O.image (· + τ)) x < 2 * w) ∧
                torusAdj p.1 p.2).card : ℝ) ≤
              ∑ q ∈ QO, ∑ p ∈ (Finset.univ.product Finset.univ).filter (fun p : Torus d L × Torus d L =>
                p.1 ∉ W ∧ p.2 ∈ W ∧ torusAdj p.1 p.2 ∧ (p.1 ∈ cubeSites L s q ∨ p.2 ∈ cubeSites L s q)),
                (((shifts.filter fun τ => 0 < distToComp (O.image (· + τ)) p.2 ∧
                  distToComp (O.image (· + τ)) p.2 ≤ 2 * w).card : ℕ) : ℝ) := by
            have hstep : ∀ τ ∈ shifts,
                (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
                  p.1 ∉ W ∧ p.2 ∈ W ∩ (Finset.univ.filter fun x =>
                    w < distToComp (O.image (· + τ)) x ∧ distToComp (O.image (· + τ)) x < 2 * w) ∧
                  torusAdj p.1 p.2).card : ℝ) ≤
                ∑ q ∈ QO, ∑ p ∈ (Finset.univ.product Finset.univ).filter (fun p : Torus d L × Torus d L =>
                  p.1 ∉ W ∧ p.2 ∈ W ∧ torusAdj p.1 p.2 ∧ (p.1 ∈ cubeSites L s q ∨ p.2 ∈ cubeSites L s q)),
                  if 0 < distToComp (O.image (· + τ)) p.2 ∧ distToComp (O.image (· + τ)) p.2 ≤ 2 * w
                  then (1 : ℝ) else 0 := by
              intro τ hτ
              have hcard_le : ((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
                  p.1 ∉ W ∧ p.2 ∈ W ∩ (Finset.univ.filter fun x =>
                    w < distToComp (O.image (· + τ)) x ∧ distToComp (O.image (· + τ)) x < 2 * w) ∧
                  torusAdj p.1 p.2).card ≤
                  ∑ q ∈ QO, (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
                    p.1 ∉ W ∧ p.2 ∈ W ∧ torusAdj p.1 p.2 ∧ (p.1 ∈ cubeSites L s q ∨ p.2 ∈ cubeSites L s q)).filter
                    fun p => 0 < distToComp (O.image (· + τ)) p.2 ∧ distToComp (O.image (· + τ)) p.2 ≤ 2 * w).card := by
                refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
                intro p hp
                rcases Finset.mem_filter.mp hp with ⟨_, hp1, hp2, hp3⟩
                rcases Finset.mem_inter.mp hp2 with ⟨hp2W, hp2Y⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp2Y
                have hpos : 0 < distToComp (O.image (· + τ)) p.2 := by omega
                have hle2 : distToComp (O.image (· + τ)) p.2 ≤ 2 * w := by omega
                have hqQO : cubeOf L s p.2 ∈ QO :=
                  cubeOf_mem_boundaryCubes_of_distToComp hs hdiv h3s (by omega) Ocubes hτ hpos hle2
                refine Finset.mem_biUnion.mpr ⟨cubeOf L s p.2, hqQO, Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
                    hp1, hp2W, hp3, Or.inr ((mem_cubeSites_iff hs hdiv _ _).mpr rfl)⟩, hpos, hle2⟩⟩
              have hcast : (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
                  p.1 ∉ W ∧ p.2 ∈ W ∩ (Finset.univ.filter fun x =>
                    w < distToComp (O.image (· + τ)) x ∧ distToComp (O.image (· + τ)) x < 2 * w) ∧
                  torusAdj p.1 p.2).card : ℝ) ≤
                  ∑ q ∈ QO, ((((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
                    p.1 ∉ W ∧ p.2 ∈ W ∧ torusAdj p.1 p.2 ∧ (p.1 ∈ cubeSites L s q ∨ p.2 ∈ cubeSites L s q)).filter
                    fun p => 0 < distToComp (O.image (· + τ)) p.2 ∧ distToComp (O.image (· + τ)) p.2 ≤ 2 * w).card : ℝ) := by
                exact_mod_cast hcard_le
              refine le_trans hcast (le_of_eq ?_)
              refine Finset.sum_congr rfl fun q _ => by simp [Finset.sum_ite]
            calc _ ≤ ∑ τ ∈ shifts, ∑ q ∈ QO, ∑ p ∈ (Finset.univ.product Finset.univ).filter
                  (fun p : Torus d L × Torus d L =>
                    p.1 ∉ W ∧ p.2 ∈ W ∧ torusAdj p.1 p.2 ∧ (p.1 ∈ cubeSites L s q ∨ p.2 ∈ cubeSites L s q)),
                    if 0 < distToComp (O.image (· + τ)) p.2 ∧ distToComp (O.image (· + τ)) p.2 ≤ 2 * w
                    then (1 : ℝ) else 0 := Finset.sum_le_sum hstep
              _ = ∑ q ∈ QO, ∑ p ∈ (Finset.univ.product Finset.univ).filter
                  (fun p : Torus d L × Torus d L =>
                    p.1 ∉ W ∧ p.2 ∈ W ∧ torusAdj p.1 p.2 ∧ (p.1 ∈ cubeSites L s q ∨ p.2 ∈ cubeSites L s q)),
                    ∑ τ ∈ shifts, if 0 < distToComp (O.image (· + τ)) p.2 ∧
                      distToComp (O.image (· + τ)) p.2 ≤ 2 * w then (1 : ℝ) else 0 := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
              _ = _ := by
                  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by
                    simp [Finset.sum_ite]
          have hbound : ∑ q ∈ QO, ∑ p ∈ (Finset.univ.product Finset.univ).filter
                (fun p : Torus d L × Torus d L =>
                  p.1 ∉ W ∧ p.2 ∈ W ∧ torusAdj p.1 p.2 ∧ (p.1 ∈ cubeSites L s q ∨ p.2 ∈ cubeSites L s q)),
                  (((shifts.filter fun τ => 0 < distToComp (O.image (· + τ)) p.2 ∧
                    distToComp (O.image (· + τ)) p.2 ≤ 2 * w).card : ℕ) : ℝ) ≤
              (4 * (d : ℝ) * (w : ℝ) * ((s ^ (d - 1) : ℕ) : ℝ)) *
                ∑ q ∈ QO, (bdryCardTouching W (cubeSites L s q) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun q _ => ?_
            calc _ ≤ ∑ _p ∈ (Finset.univ.product Finset.univ).filter (fun p : Torus d L × Torus d L =>
                  p.1 ∉ W ∧ p.2 ∈ W ∧ torusAdj p.1 p.2 ∧ (p.1 ∈ cubeSites L s q ∨ p.2 ∈ cubeSites L s q)),
                  (4 * (d : ℝ) * (w : ℝ) * ((s ^ (d - 1) : ℕ) : ℝ)) := by
                    refine Finset.sum_le_sum fun p _ => ?_
                    have hc := card_shifts_distToComp_le hs hdiv h3s (by omega : 2 * w ≤ s) Ocubes p.2
                    have hcast : ((shifts.filter fun τ => 0 < distToComp (O.image (· + τ)) p.2 ∧
                        distToComp (O.image (· + τ)) p.2 ≤ 2 * w).card : ℝ) ≤
                        ((2 * d * (2 * w) * s ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast hc
                    simp only [Nat.cast_mul, Nat.cast_ofNat] at hcast; linarith
              _ = _ := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
          have hdiv := div_le_div_of_nonneg_right (hsum_eq.trans hbound) hSh_pos.le
          refine le_trans hdiv (le_of_eq ?_)
          rw [mul_div_right_comm, mul_div_assoc (4 * (d : ℝ) * (w : ℝ)), hs_pow]; ring
        have hW_site : ∀ (W : Finset (Torus d L)) (m : ℕ), 1 ≤ m → 2 * m < s →
            (∑ τ ∈ shifts, ((W.filter fun x => distToComp (O.image (· + τ)) x = m).card : ℝ)) /
              (shifts.card : ℝ) ≤
            (2 * (d : ℝ) / (s : ℝ)) * ∑ q ∈ QO, ((W ∩ cubeSites L s q).card : ℝ) := by
          intro W m hm1 hm2
          have hsum_eq : ∑ τ ∈ shifts, ((W.filter fun x => distToComp (O.image (· + τ)) x = m).card : ℝ) ≤
              ∑ q ∈ QO, ∑ x ∈ W ∩ cubeSites L s q,
                (((shifts.filter fun τ => distToComp (O.image (· + τ)) x = m).card : ℕ) : ℝ) := by
            have hstep : ∀ τ ∈ shifts,
                ((W.filter fun x => distToComp (O.image (· + τ)) x = m).card : ℝ) ≤
                ∑ q ∈ QO, ∑ x ∈ W ∩ cubeSites L s q,
                  if distToComp (O.image (· + τ)) x = m then (1 : ℝ) else 0 := by
              intro τ hτ
              have hcard_le : (W.filter fun x => distToComp (O.image (· + τ)) x = m).card ≤
                  ∑ q ∈ QO, ((W ∩ cubeSites L s q).filter fun x =>
                    distToComp (O.image (· + τ)) x = m).card := by
                refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
                intro x hx
                simp only [Finset.mem_filter] at hx
                have hpos : 0 < distToComp (O.image (· + τ)) x := by omega
                have hlem : distToComp (O.image (· + τ)) x ≤ m := by omega
                have hqQO : cubeOf L s x ∈ QO :=
                  cubeOf_mem_boundaryCubes_of_distToComp (m := m) hs hdiv h3s (by omega) Ocubes hτ
                    hpos hlem
                simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_inter,
                  mem_cubeSites_iff hs hdiv]
                exact ⟨cubeOf L s x, hqQO, ⟨hx.1, rfl⟩, hx.2⟩
              have hcast : ((W.filter fun x => distToComp (O.image (· + τ)) x = m).card : ℝ) ≤
                  ∑ q ∈ QO, (((W ∩ cubeSites L s q).filter fun x =>
                    distToComp (O.image (· + τ)) x = m).card : ℝ) := by exact_mod_cast hcard_le
              refine le_trans hcast (le_of_eq ?_)
              refine Finset.sum_congr rfl fun q _ => by simp [Finset.sum_ite]
            calc _ ≤ ∑ τ ∈ shifts, ∑ q ∈ QO, ∑ x ∈ W ∩ cubeSites L s q,
                  if distToComp (O.image (· + τ)) x = m then (1 : ℝ) else 0 := Finset.sum_le_sum hstep
              _ = ∑ q ∈ QO, ∑ x ∈ W ∩ cubeSites L s q,
                  ∑ τ ∈ shifts, if distToComp (O.image (· + τ)) x = m then (1 : ℝ) else 0 := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
              _ = _ := by
                  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun x _ => by
                    simp [Finset.sum_ite]
          have hbound : ∑ q ∈ QO, ∑ x ∈ W ∩ cubeSites L s q,
                (((shifts.filter fun τ => distToComp (O.image (· + τ)) x = m).card : ℕ) : ℝ) ≤
              (2 * (d : ℝ) * ((s ^ (d - 1) : ℕ) : ℝ)) *
                ∑ q ∈ QO, ((W ∩ cubeSites L s q).card : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun q _ => ?_
            calc _ ≤ ∑ _x ∈ W ∩ cubeSites L s q, (2 * (d : ℝ) * ((s ^ (d - 1) : ℕ) : ℝ)) := by
                  refine Finset.sum_le_sum fun x _ => ?_
                  have hc := card_shifts_distToComp_eq hs hdiv h3s hm1 hm2 Ocubes x
                  have hcast : ((shifts.filter fun τ => distToComp (O.image (· + τ)) x = m).card : ℝ) ≤
                      ((2 * d * s ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast hc
                  simp only [Nat.cast_mul, Nat.cast_ofNat] at hcast; linarith
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          have hdiv := div_le_div_of_nonneg_right (hsum_eq.trans hbound) hSh_pos.le
          refine le_trans hdiv (le_of_eq ?_)
          rw [mul_div_right_comm, mul_div_assoc (2 * (d : ℝ)), hs_pow]; ring
        -- Combine hW_bdry and hW_site over W
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hLHS_rw : (2 * ∑ W : Finset (Torus d L), ∑ τ ∈ shifts, f.heavyLaw W *
              ((((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
                  p.1 ∉ W ∧ p.2 ∈ W ∩ (Finset.univ.filter fun x =>
                    w < distToComp (O.image (· + τ)) x ∧ distToComp (O.image (· + τ)) x < 2 * w) ∧
                  torusAdj p.1 p.2).card : ℝ) +
                2 * (d : ℝ) * (((W.filter fun x => distToComp (O.image (· + τ)) x = 2 * w).card : ℝ) +
                  ((W.filter fun x => distToComp (O.image (· + τ)) x = w).card : ℝ)))) /
              (shifts.card : ℝ) =
            ∑ W : Finset (Torus d L), f.heavyLaw W * (2 * (
              ((∑ τ ∈ shifts, (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
                p.1 ∉ W ∧ p.2 ∈ W ∩ (Finset.univ.filter fun x =>
                  w < distToComp (O.image (· + τ)) x ∧ distToComp (O.image (· + τ)) x < 2 * w) ∧
                torusAdj p.1 p.2).card : ℝ)) / (shifts.card : ℝ)) +
              2 * (d : ℝ) * (
                ((∑ τ ∈ shifts, ((W.filter fun x => distToComp (O.image (· + τ)) x = 2 * w).card : ℝ)) /
                  (shifts.card : ℝ)) +
                ((∑ τ ∈ shifts, ((W.filter fun x => distToComp (O.image (· + τ)) x = w).card : ℝ)) /
                  (shifts.card : ℝ))))) := by
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun W _ => ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
          ring
        rw [hLHS_rw]
        have hRHS_rw : (16 * (d : ℝ) ^ 2 / (s : ℝ)) * ∑ q ∈ QO, ∑ W : Finset (Torus d L),
              f.heavyLaw W * ((w : ℝ) * (bdryCardTouching W (cubeSites L s q) : ℝ) +
                ((W ∩ cubeSites L s q).card : ℝ)) =
            ∑ W : Finset (Torus d L), f.heavyLaw W *
              ((16 * (d : ℝ) ^ 2 / (s : ℝ)) * (w : ℝ) *
                (∑ q ∈ QO, (bdryCardTouching W (cubeSites L s q) : ℝ)) +
              (16 * (d : ℝ) ^ 2 / (s : ℝ)) *
                (∑ q ∈ QO, ((W ∩ cubeSites L s q).card : ℝ))) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun W _ => ?_
          simp only [mul_add, ← Finset.mul_sum, Finset.sum_add_distrib]
          ring
        rw [hRHS_rw]
        refine Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left ?_ (f.heavyLaw_nonneg W)
        have h1 := hW_bdry W
        have h2 := hW_site W (2 * w) (by omega) (by omega)
        have h3 := hW_site W w hw (by omega)
        have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
        have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        have hbd_nn : 0 ≤ ∑ q ∈ QO, (bdryCardTouching W (cubeSites L s q) : ℝ) :=
          Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        have h8_le_16 : 8 * (d : ℝ) * (w : ℝ) / (s : ℝ) ≤ 16 * (d : ℝ) ^ 2 / (s : ℝ) * (w : ℝ) := by
          have h8 : 8 * (d : ℝ) ≤ 16 * (d : ℝ) ^ 2 := by nlinarith
          have h8' := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h8 hs_pos.le) hw_pos.le
          rw [mul_div_right_comm]; exact h8'
        have h1' : 2 * (4 * (d : ℝ) * (w : ℝ) / (s : ℝ) *
              ∑ q ∈ QO, (bdryCardTouching W (cubeSites L s q) : ℝ)) ≤
            16 * (d : ℝ) ^ 2 / (s : ℝ) * (w : ℝ) *
              ∑ q ∈ QO, (bdryCardTouching W (cubeSites L s q) : ℝ) := by
          have : 2 * (4 * (d : ℝ) * (w : ℝ) / (s : ℝ)) = 8 * (d : ℝ) * (w : ℝ) / (s : ℝ) := by ring
          nlinarith [h8_le_16, hbd_nn]
        have h23 : 2 * (2 * (d : ℝ) *
              (2 * (d : ℝ) / (s : ℝ) * ∑ q ∈ QO, ((W ∩ cubeSites L s q).card : ℝ) +
                2 * (d : ℝ) / (s : ℝ) * ∑ q ∈ QO, ((W ∩ cubeSites L s q).card : ℝ))) =
            16 * (d : ℝ) ^ 2 / (s : ℝ) * ∑ q ∈ QO, ((W ∩ cubeSites L s q).card : ℝ) := by ring
        nlinarith [h1, h2, h3, h1', h23, hd_nn]
      have hsum := div_le_div_of_nonneg_right (Finset.sum_le_sum hPerTau) hSh_pos.le
      have hC_ge1 : 128 * (d : ℝ) ^ 2 ≤ C := by
        have hnn : 0 ≤ 24 * (d : ℝ) + 24 * (d : ℝ) / c_star := by positivity
        exact le_trans (by linarith : (128 * (d : ℝ) ^ 2 : ℝ) ≤
          128 * (d : ℝ) ^ 2 + 24 * (d : ℝ) + 24 * (d : ℝ) / c_star)
          (le_trans (le_max_right _ _) (le_max_right _ _))
      have hC_ge2 : 48 * (d : ℝ) ^ 2 ≤ C := by linarith
      have hC_ge3 : 24 * (d : ℝ) + 24 * (d : ℝ) / c_star ≤ C := by
        have hnn : 0 ≤ 128 * (d : ℝ) ^ 2 := by positivity
        exact le_trans (by linarith : 24 * (d : ℝ) + 24 * (d : ℝ) / c_star ≤
          128 * (d : ℝ) ^ 2 + 24 * (d : ℝ) + 24 * (d : ℝ) / c_star)
          (le_trans (le_max_right _ _) (le_max_right _ _))
      have hC_ge4 : 16 * (d : ℝ) ^ 2 ≤ C := by linarith
      have hpe_dom : (128 * (d : ℝ) ^ 2 / (w : ℝ) + 48 * (d : ℝ) ^ 2 * b +
            (24 * (d : ℝ) + 24 * (d : ℝ) / c_star) * (w : ℝ) * η) *
            ((s ^ (d - 1) : ℕ) : ℝ) * nO +
          (16 * (d : ℝ) ^ 2 / (s : ℝ)) * ∑ q ∈ QO, ∑ W : Finset (Torus d L), f.heavyLaw W *
            ((w : ℝ) * (bdryCardTouching W (cubeSites L s q) : ℝ) +
              ((W ∩ cubeSites L s q).card : ℝ)) ≤ pe := by
        dsimp only [pe]
        refine add_le_add ?_ ?_
        · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
            (Nat.cast_nonneg _)
          have h1 : 128 * (d : ℝ) ^ 2 / (w : ℝ) ≤ C * ((1 : ℝ) / (w : ℝ)) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right hC_ge1 hw_pos.le
          have h2 : 48 * (d : ℝ) ^ 2 * b ≤ C * b := mul_le_mul_of_nonneg_right hC_ge2 hb.le
          have h3 : (24 * (d : ℝ) + 24 * (d : ℝ) / c_star) * (w : ℝ) * η ≤ C * ((w : ℝ) * η) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hC_ge3 (by positivity)
          linarith
        · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC_ge4 hs_pos.le)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun W _ =>
              mul_nonneg (f.heavyLaw_nonneg W)
                (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
      have hSplit_tau :
          (∑ τ ∈ shifts, (localFe d L U T μ μL (gasPhi O w τ) f +
            ((∑ x : Torus d L, (gasPhiPrime O w τ x) ^ 2) / ((L ^ d : ℕ) : ℝ)) *
              freeEnergyFunc d L U T μ μL Φe +
            phiE d L U T μ μL b s * (∑ x : Torus d L, (gasCutoff O w τ x) ^ 2) +
            (128 * (d : ℝ) ^ 2 / (w : ℝ) + 48 * (d : ℝ) ^ 2 * b +
              (24 * (d : ℝ) + 24 * (d : ℝ) / c_star) * (w : ℝ) * η) *
              ((s ^ (d - 1) : ℕ) : ℝ) * nO +
            3 * εL * ((L ^ d : ℕ) : ℝ) +
            2 * ∑ W : Finset (Torus d L), f.heavyLaw W *
              ((((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
                  p.1 ∉ W ∧ p.2 ∈ W ∩ (Finset.univ.filter fun x =>
                    w < distToComp (O.image (· + τ)) x ∧ distToComp (O.image (· + τ)) x < 2 * w) ∧
                  torusAdj p.1 p.2).card : ℝ) +
                2 * (d : ℝ) * (((W.filter fun x => distToComp (O.image (· + τ)) x = 2 * w).card : ℝ) +
                  ((W.filter fun x => distToComp (O.image (· + τ)) x = w).card : ℝ))))) /
            (shifts.card : ℝ) =
          avgFe +
          (((∑ τ ∈ shifts, ∑ x : Torus d L, (gasPhiPrime O w τ x) ^ 2) / (shifts.card : ℝ)) /
            ((L ^ d : ℕ) : ℝ)) * freeEnergyFunc d L U T μ μL Φe +
          phiE d L U T μ μL b s *
            ((∑ τ ∈ shifts, ∑ x : Torus d L, (gasCutoff O w τ x) ^ 2) / (shifts.card : ℝ)) +
          (128 * (d : ℝ) ^ 2 / (w : ℝ) + 48 * (d : ℝ) ^ 2 * b +
            (24 * (d : ℝ) + 24 * (d : ℝ) / c_star) * (w : ℝ) * η) *
            ((s ^ (d - 1) : ℕ) : ℝ) * nO +
          3 * εL * ((L ^ d : ℕ) : ℝ) +
          (∑ τ ∈ shifts, 2 * ∑ W : Finset (Torus d L), f.heavyLaw W *
            ((((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
                p.1 ∉ W ∧ p.2 ∈ W ∩ (Finset.univ.filter fun x =>
                  w < distToComp (O.image (· + τ)) x ∧ distToComp (O.image (· + τ)) x < 2 * w) ∧
                torusAdj p.1 p.2).card : ℝ) +
              2 * (d : ℝ) * (((W.filter fun x => distToComp (O.image (· + τ)) x = 2 * w).card : ℝ) +
                ((W.filter fun x => distToComp (O.image (· + τ)) x = w).card : ℝ)))) /
            (shifts.card : ℝ) := by
        simp only [Finset.sum_add_distrib, add_div]
        congr 1
        congr 1
        · congr 1
          · congr 1
            · congr 1
              · rw [← Finset.sum_mul, ← Finset.sum_div]; ring
            · rw [← Finset.mul_sum]; ring
          · rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hSh_pos.ne']
        · rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hSh_pos.ne']
      rw [hSplit_tau] at hsum
      rw [hεL_eq]
      linarith [hsum, hBdryAvg, hpe_dom]
    -- Heavy density penalty bound for Ξ
    have hPen_le : (((L ^ d : ℕ) : ℝ) / (s : ℝ)) * max 0 (heavyDensityFinite Ξ - 3 * b) ≤
        ((1 : ℝ) / (s : ℝ)) * max 0 (avgW - 3 * b * avgVol) +
        (((∑ τ ∈ shifts, ∑ x : Torus d L, (gasPhiPrime O w τ x) ^ 2) / (shifts.card : ℝ)) /
          ((L ^ d : ℕ) : ℝ)) *
          ((((L ^ d : ℕ) : ℝ) / (s : ℝ)) * max 0 (heavyDensityFinite Φe - 3 * b)) := by
      have hgΞ : heavyDensityFinite Ξ = ∑ i : ι, p i * heavyDensityFinite (S i) :=
        heavyDensityFinite_mixState p hp0 hp1 S
      have hg_le : ((L ^ d : ℕ) : ℝ) * (heavyDensityFinite Ξ - 3 * b) ≤
          (avgW - 3 * b * avgVol) +
          (((∑ τ ∈ shifts, ∑ x : Torus d L, (gasPhiPrime O w τ x) ^ 2) / (shifts.card : ℝ)) /
            ((L ^ d : ℕ) : ℝ)) *
            (((L ^ d : ℕ) : ℝ) * (heavyDensityFinite Φe - 3 * b)) := by
        have hPerTau : ∀ τ ∈ shifts,
            (∑ t : Torus d L, heavyDensityFinite (gluedStateE O w hw T μ hT hL3 τ (hImg_ne τ) f Φe t)) ≤
              (∑ W, f.heavyLaw W * ∑ x ∈ W, (gasPhi O w τ x) ^ 2) +
              (∑ x : Torus d L, (gasPhiPrime O w τ x) ^ 2) * heavyDensityFinite Φe := by
          intro τ _
          let Oτ := O.image (· + τ)
          let X : Finset (Torus d L) := Finset.univ.filter fun x => 2 * w ≤ distToComp Oτ x
          let X' : Finset (Torus d L) := Finset.univ.filter fun x => distToComp Oτ x = 0
          have hdisj : Disjoint X X' := by
            rw [Finset.disjoint_left]; intro x hx hx'
            simp only [X, X', Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'; omega
          have hPerT : ∀ t : Torus d L,
              ((L ^ d : ℕ) : ℝ) *
                heavyDensityFinite (gluedStateE O w hw T μ hT hL3 τ (hImg_ne τ) f Φe t) =
              (∑ W₁, f.heavyLaw W₁ * ((W₁ ∩ X).card : ℝ)) +
              (∑ W₂, (translateState Φe t).heavyLaw W₂ * ((W₂ ∩ X').card : ℝ)) := by
            intro t
            let Φt := translateState Φe t
            let PX := marginalLaw f.heavyLaw X
            let PX' := marginalLaw Φt.heavyLaw X'
            unfold heavyDensityFinite
            rw [mul_div_cancel₀ _ hN.ne']
            have hInter : ∀ S₁ ∈ X.powerset, ∀ S₂ ∈ X'.powerset, (S₁ ∪ S₂) ∩ X = S₁ ∧ (S₁ ∪ S₂) ∩ X' = S₂ := by
              intro S₁ hS₁ S₂ hS₂
              simp only [Finset.mem_powerset] at hS₁ hS₂
              exact ⟨by rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hS₁,
                  Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_right hS₂).symm, Finset.union_empty],
                by rw [Finset.union_inter_distrib_right,
                  Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hS₁),
                  Finset.inter_eq_left.mpr hS₂, Finset.empty_union]⟩
            have hU1 : ∑ S₁ ∈ X.powerset, PX S₁ = 1 := by
              rw [← marginalLaw_sum f.heavyLaw f.heavyLaw_sum X]
              exact Finset.sum_subset (Finset.subset_univ _) fun S₁ _ hS₁ =>
                marginalLaw_eq_zero_of_not_subset _ _ _ (Finset.mem_powerset.not.mp hS₁)
            have hV1 : ∑ S₂ ∈ X'.powerset, PX' S₂ = 1 := by
              rw [← marginalLaw_sum Φt.heavyLaw Φt.heavyLaw_sum X']
              exact Finset.sum_subset (Finset.subset_univ _) fun S₂ _ hS₂ =>
                marginalLaw_eq_zero_of_not_subset _ _ _ (Finset.mem_powerset.not.mp hS₂)
            rw [sum_powerset_disjoint_union hdisj _ (fun W hW => by
              change (if W ⊆ X ∪ X' then _ else (0 : ℝ)) * _ = 0
              rw [if_neg hW, zero_mul])]
            have hcard_u : ∀ S₁ ∈ X.powerset, ∀ S₂ ∈ X'.powerset,
                ((S₁ ∪ S₂).card : ℝ) = (S₁.card : ℝ) + (S₂.card : ℝ) := fun S₁ hS₁ S₂ hS₂ => by
              have hdUV : Disjoint S₁ S₂ := hdisj.mono (Finset.mem_powerset.mp hS₁) (Finset.mem_powerset.mp hS₂)
              rw [Finset.card_union_of_disjoint hdUV]; push_cast; rfl
            calc ∑ S₁ ∈ X.powerset, ∑ S₂ ∈ X'.powerset,
                    (gluedStateE O w hw T μ hT hL3 τ (hImg_ne τ) f Φe t).heavyLaw (S₁ ∪ S₂) *
                      ((S₁ ∪ S₂).card : ℝ)
                = ∑ S₁ ∈ X.powerset, ∑ S₂ ∈ X'.powerset,
                    (PX S₁ * PX' S₂ * (S₁.card : ℝ) + PX S₁ * PX' S₂ * (S₂.card : ℝ)) := by
                  refine Finset.sum_congr rfl fun S₁ hS₁ => Finset.sum_congr rfl fun S₂ hS₂ => ?_
                  have hsub : S₁ ∪ S₂ ⊆ X ∪ X' :=
                    Finset.union_subset_union (Finset.mem_powerset.mp hS₁) (Finset.mem_powerset.mp hS₂)
                  have hlaw : (gluedStateE O w hw T μ hT hL3 τ (hImg_ne τ) f Φe t).heavyLaw (S₁ ∪ S₂) =
                      PX S₁ * PX' S₂ := by
                    change (if S₁ ∪ S₂ ⊆ X ∪ X' then PX ((S₁ ∪ S₂) ∩ X) * PX' ((S₁ ∪ S₂) ∩ X') else 0) = _
                    rw [if_pos hsub, (hInter S₁ hS₁ S₂ hS₂).1, (hInter S₁ hS₁ S₂ hS₂).2]
                  rw [hlaw, hcard_u S₁ hS₁ S₂ hS₂]; ring
              _ = (∑ S₁ ∈ X.powerset, PX S₁ * (S₁.card : ℝ)) * (∑ S₂ ∈ X'.powerset, PX' S₂) +
                  (∑ S₁ ∈ X.powerset, PX S₁) * (∑ S₂ ∈ X'.powerset, PX' S₂ * (S₂.card : ℝ)) := by
                  simp only [Finset.sum_add_distrib]
                  congr 1
                  · rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun S₁ _ => ?_
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S₂ _ => by ring
                  · rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun S₁ _ => ?_
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S₂ _ => by ring
              _ = (∑ S₁ ∈ X.powerset, PX S₁ * (S₁.card : ℝ)) +
                  (∑ S₂ ∈ X'.powerset, PX' S₂ * (S₂.card : ℝ)) := by rw [hU1, hV1, mul_one, one_mul]
              _ = _ := by
                  congr 1
                  · simp only [PX, marginalLaw, Finset.sum_mul]; rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun W₁ _ => by
                      simp only [ite_mul, zero_mul]
                      rw [Finset.sum_ite_eq, if_pos (Finset.mem_powerset.mpr Finset.inter_subset_right)]
                  · simp only [PX', marginalLaw, Finset.sum_mul]; rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun W₂ _ => by
                      simp only [ite_mul, zero_mul]
                      rw [Finset.sum_ite_eq, if_pos (Finset.mem_powerset.mpr Finset.inter_subset_right)]
          have hSumT : ∑ t : Torus d L, heavyDensityFinite
                (gluedStateE O w hw T μ hT hL3 τ (hImg_ne τ) f Φe t) =
              (∑ W₁, f.heavyLaw W₁ * ((W₁ ∩ X).card : ℝ)) + (X'.card : ℝ) * heavyDensityFinite Φe := by
            have hmulN : ((L ^ d : ℕ) : ℝ) * ∑ t : Torus d L, heavyDensityFinite
                  (gluedStateE O w hw T μ hT hL3 τ (hImg_ne τ) f Φe t) =
                ((L ^ d : ℕ) : ℝ) * ((∑ W₁, f.heavyLaw W₁ * ((W₁ ∩ X).card : ℝ)) +
                  (X'.card : ℝ) * heavyDensityFinite Φe) := by
              rw [Finset.mul_sum]
              simp_rw [hPerT, Finset.sum_add_distrib, Finset.sum_const, card_univ_torus, nsmul_eq_mul]
              rw [mul_add]; congr 1
              rw [sum_translate_heavy]
              have hIn : ∀ W₀ : Finset (Torus d L), ∑ t : Torus d L, (((W₀.image (· + t)) ∩ X').card : ℝ) =
                  (X'.card : ℝ) * (W₀.card : ℝ) := fun W₀ => by
                have hSite : ∀ t, (((W₀.image (· + t)) ∩ X').card : ℝ) =
                    ∑ x : Torus d L, (if x ∈ X' then (1 : ℝ) else 0) * (if x - t ∈ W₀ then (1 : ℝ) else 0) := by
                  intro t
                  have : ∑ x : Torus d L, (if x ∈ X' then (1 : ℝ) else 0) * (if x - t ∈ W₀ then (1 : ℝ) else 0) =
                      ∑ x : Torus d L, if x ∈ (W₀.image (· + t)) ∩ X' then (1 : ℝ) else 0 := by
                    refine Finset.sum_congr rfl fun x _ => ?_
                    have hiff : x ∈ W₀.image (· + t) ↔ x - t ∈ W₀ := by
                      constructor
                      · intro h; rcases Finset.mem_image.mp h with ⟨y, hy, rfl⟩; simpa using hy
                      · intro h; exact Finset.mem_image.mpr ⟨x - t, h, sub_add_cancel x t⟩
                    by_cases h1 : x ∈ X' <;> by_cases h2 : x - t ∈ W₀ <;>
                      simp only [Finset.mem_inter, h1, h2, hiff, and_self, and_false, and_true,
                        ↓reduceIte, mul_one, mul_zero, zero_mul]
                  rw [this, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                    nsmul_eq_mul, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
                simp_rw [hSite]
                rw [sum_translate_site (fun x => if x ∈ X' then (1 : ℝ) else 0) (fun u => if u ∈ W₀ then (1 : ℝ) else 0)]
                simp [Finset.sum_ite]
              simp_rw [hIn]
              unfold heavyDensityFinite
              have : ∑ W₀, Φe.heavyLaw W₀ * ((X'.card : ℝ) * (W₀.card : ℝ)) =
                  (X'.card : ℝ) * ∑ W₀, Φe.heavyLaw W₀ * (W₀.card : ℝ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun W₀ _ => by ring
              rw [this]
              have hc : ∀ a b : ℝ, ((L ^ d : ℕ) : ℝ) * (a * (b / ((L ^ d : ℕ) : ℝ))) = a * b :=
                fun a b => by field_simp [hN.ne']
              exact (hc _ _).symm
            exact mul_left_cancel₀ hN.ne' hmulN
          rw [hSumT]
          refine add_le_add ?_ ?_
          · refine Finset.sum_le_sum fun W₁ _ => mul_le_mul_of_nonneg_left ?_ (f.heavyLaw_nonneg W₁)
            calc ((W₁ ∩ X).card : ℝ) = ∑ x ∈ W₁ ∩ X, (1 : ℝ) := by simp
              _ = ∑ x ∈ W₁ ∩ X, (gasPhi O w τ x) ^ 2 := Finset.sum_congr rfl fun x hx => by
                  rw [gasPhi_eq_one_of_ge hw (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2]; norm_num
              _ ≤ ∑ x ∈ W₁, (gasPhi O w τ x) ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ => sq_nonneg _
          · refine mul_le_mul_of_nonneg_right ?_ (heavyDensityFinite_mem_Icc Φe).1
            calc (X'.card : ℝ) = ∑ x ∈ X', (1 : ℝ) := by simp
              _ = ∑ x ∈ X', (gasPhiPrime O w τ x) ^ 2 := Finset.sum_congr rfl fun x hx => by
                  rw [gasPhiPrime_eq_one_of_zero (w := w) (hImg_ne τ) (Finset.mem_filter.mp hx).2]; norm_num
              _ ≤ ∑ x : Torus d L, (gasPhiPrime O w τ x) ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
        have hVol_part : ∀ τ : Torus d L,
            (∑ x : Torus d L, (gasPhi O w τ x) ^ 2) +
            (∑ x : Torus d L, (gasPhiPrime O w τ x) ^ 2) ≤ ((L ^ d : ℕ) : ℝ) := fun τ => by
          rw [← Finset.sum_add_distrib]
          calc ∑ x : Torus d L, ((gasPhi O w τ x) ^ 2 + (gasPhiPrime O w τ x) ^ 2)
              ≤ ∑ _x : Torus d L, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
                have h1 := (gasCutoffs_props O w hw τ x).2.2.2
                nlinarith [sq_nonneg (gasCutoff O w τ x)]
            _ = ((L ^ d : ℕ) : ℝ) := by simp [card_univ_torus]
        have hVol_avg : avgVol +
            (∑ τ ∈ shifts, ∑ x : Torus d L, (gasPhiPrime O w τ x) ^ 2) / (shifts.card : ℝ) ≤
            ((L ^ d : ℕ) : ℝ) := by
          dsimp only [avgVol]
          rw [← add_div, ← Finset.sum_add_distrib, div_le_iff₀ hSh_pos]
          calc ∑ τ ∈ shifts, ((∑ x, (gasPhi O w τ x) ^ 2) + (∑ x, (gasPhiPrime O w τ x) ^ 2))
              ≤ ∑ _τ ∈ shifts, ((L ^ d : ℕ) : ℝ) := Finset.sum_le_sum fun τ _ => hVol_part τ
            _ = ((L ^ d : ℕ) : ℝ) * (shifts.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hgΞ_le : ((L ^ d : ℕ) : ℝ) * heavyDensityFinite Ξ ≤
            avgW + ((∑ τ ∈ shifts, ∑ x : Torus d L, (gasPhiPrime O w τ x) ^ 2) / (shifts.card : ℝ)) *
              heavyDensityFinite Φe := by
          rw [hgΞ, Fintype.sum_prod_type]
          simp only [p, S]
          rw [Finset.sum_coe_sort shifts (fun τ => ∑ t : Torus d L,
            1 / ((shifts.card : ℝ) * ((L ^ d : ℕ) : ℝ)) *
              heavyDensityFinite (gluedStateE O w hw T μ hT hL3 τ (hImg_ne τ) f Φe t))]
          have hstep : ((L ^ d : ℕ) : ℝ) * ∑ τ ∈ shifts, ∑ t : Torus d L,
              1 / ((shifts.card : ℝ) * ((L ^ d : ℕ) : ℝ)) *
                heavyDensityFinite (gluedStateE O w hw T μ hT hL3 τ (hImg_ne τ) f Φe t) =
              (∑ τ ∈ shifts, ∑ t : Torus d L,
                heavyDensityFinite (gluedStateE O w hw T μ hT hL3 τ (hImg_ne τ) f Φe t)) /
                (shifts.card : ℝ) := by
            have hcancel : ∀ x : ℝ, ((L ^ d : ℕ) : ℝ) *
                (1 / ((shifts.card : ℝ) * ((L ^ d : ℕ) : ℝ)) * x) = x / (shifts.card : ℝ) := fun x => by
              calc ((L ^ d : ℕ) : ℝ) * (1 / ((shifts.card : ℝ) * ((L ^ d : ℕ) : ℝ)) * x)
                  = (((L ^ d : ℕ) : ℝ) * ((L ^ d : ℕ) : ℝ)⁻¹) * (x / (shifts.card : ℝ)) := by ring
                _ = 1 * (x / (shifts.card : ℝ)) := by rw [mul_inv_cancel₀ hN.ne']
                _ = x / (shifts.card : ℝ) := one_mul _
            rw [Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [Finset.mul_sum, Finset.sum_div]
            exact Finset.sum_congr rfl fun t _ => hcancel _
          rw [hstep]
          have hsum := div_le_div_of_nonneg_right (Finset.sum_le_sum hPerTau) hSh_pos.le
          refine le_trans hsum (le_of_eq ?_)
          dsimp only [avgW]
          rw [Finset.sum_add_distrib, add_div, ← Finset.sum_mul, mul_div_right_comm]
        have hsimpl : (((∑ τ ∈ shifts, ∑ x : Torus d L, (gasPhiPrime O w τ x) ^ 2) / (shifts.card : ℝ)) /
            ((L ^ d : ℕ) : ℝ)) * (((L ^ d : ℕ) : ℝ) * (heavyDensityFinite Φe - 3 * b)) =
            ((∑ τ ∈ shifts, ∑ x : Torus d L, (gasPhiPrime O w τ x) ^ 2) / (shifts.card : ℝ)) *
              (heavyDensityFinite Φe - 3 * b) := by
          have hc : ∀ a b : ℝ, (a / ((L ^ d : ℕ) : ℝ)) * (((L ^ d : ℕ) : ℝ) * b) = a * b :=
            fun a b => by field_simp [hN.ne']
          exact hc _ _
        rw [hsimpl]
        nlinarith [hgΞ_le, hVol_avg, hb]
      have hfrac0 : 0 ≤ ((∑ τ ∈ shifts, ∑ x : Torus d L, (gasPhiPrime O w τ x) ^ 2) / (shifts.card : ℝ)) /
          ((L ^ d : ℕ) : ℝ) :=
        div_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          hSh_pos.le) hN.le
      have hmax_le : max 0 (((L ^ d : ℕ) : ℝ) * (heavyDensityFinite Ξ - 3 * b)) ≤
          max 0 (avgW - 3 * b * avgVol) +
          (((∑ τ ∈ shifts, ∑ x : Torus d L, (gasPhiPrime O w τ x) ^ 2) / (shifts.card : ℝ)) /
            ((L ^ d : ℕ) : ℝ)) *
            max 0 (((L ^ d : ℕ) : ℝ) * (heavyDensityFinite Φe - 3 * b)) := by
        have hmul_max : (((∑ τ ∈ shifts, ∑ x : Torus d L, (gasPhiPrime O w τ x) ^ 2) / (shifts.card : ℝ)) /
            ((L ^ d : ℕ) : ℝ)) *
            max 0 (((L ^ d : ℕ) : ℝ) * (heavyDensityFinite Φe - 3 * b)) =
            max 0 ((((∑ τ ∈ shifts, ∑ x : Torus d L, (gasPhiPrime O w τ x) ^ 2) / (shifts.card : ℝ)) /
              ((L ^ d : ℕ) : ℝ)) *
              (((L ^ d : ℕ) : ℝ) * (heavyDensityFinite Φe - 3 * b))) := by
          rw [mul_max_of_nonneg _ _ hfrac0, mul_zero]
        rw [hmul_max]
        exact max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
          (le_trans hg_le (add_le_add (le_max_right _ _) (le_max_right _ _)))
      have hL : (((L ^ d : ℕ) : ℝ) / (s : ℝ)) * max 0 (heavyDensityFinite Ξ - 3 * b) =
          ((1 : ℝ) / (s : ℝ)) * max 0 (((L ^ d : ℕ) : ℝ) * (heavyDensityFinite Ξ - 3 * b)) := by
        have h1 : ((L ^ d : ℕ) : ℝ) * max 0 (heavyDensityFinite Ξ - 3 * b) =
            max 0 (((L ^ d : ℕ) : ℝ) * (heavyDensityFinite Ξ - 3 * b)) := by
          rw [mul_max_of_nonneg _ _ hN.le, mul_zero]
        rw [← h1]; ring
      have hR : (((L ^ d : ℕ) : ℝ) / (s : ℝ)) * max 0 (heavyDensityFinite Φe - 3 * b) =
          ((1 : ℝ) / (s : ℝ)) * max 0 (((L ^ d : ℕ) : ℝ) * (heavyDensityFinite Φe - 3 * b)) := by
        have h1 : ((L ^ d : ℕ) : ℝ) * max 0 (heavyDensityFinite Φe - 3 * b) =
            max 0 (((L ^ d : ℕ) : ℝ) * (heavyDensityFinite Φe - 3 * b)) := by
          rw [mul_max_of_nonneg _ _ hN.le, mul_zero]
        rw [← h1]; ring
      rw [hL, hR]
      have := mul_le_mul_of_nonneg_left hmax_le (div_nonneg zero_le_one hs_pos.le)
      linarith
    -- Final combination using ∑ (φ^2 + φ'^2 + ψ^2) = N and restrictedFe Φe = phiE * N
    have hPartSum : avgVol +
        (∑ τ ∈ shifts, ∑ x : Torus d L, (gasPhiPrime O w τ x) ^ 2) / (shifts.card : ℝ) +
        (∑ τ ∈ shifts, ∑ x : Torus d L, (gasCutoff O w τ x) ^ 2) / (shifts.card : ℝ) =
        ((L ^ d : ℕ) : ℝ) := by
      dsimp only [avgVol]
      rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hEq : ∀ τ : Torus d L,
          (∑ x : Torus d L, (gasPhi O w τ x) ^ 2) +
          (∑ x : Torus d L, (gasPhiPrime O w τ x) ^ 2) +
          (∑ x : Torus d L, (gasCutoff O w τ x) ^ 2) = ((L ^ d : ℕ) : ℝ) := fun τ => by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        calc ∑ x : Torus d L, ((gasPhi O w τ x) ^ 2 + (gasPhiPrime O w τ x) ^ 2 + (gasCutoff O w τ x) ^ 2)
            = ∑ _x : Torus d L, (1 : ℝ) := Finset.sum_congr rfl fun x _ =>
              (gasCutoffs_props O w hw τ x).2.2.2
          _ = ((L ^ d : ℕ) : ℝ) := by simp [card_univ_torus]
      simp_rw [hEq, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hSh_pos.ne']
    have hRest_Φe :
        (((∑ τ ∈ shifts, ∑ x : Torus d L, (gasPhiPrime O w τ x) ^ 2) / (shifts.card : ℝ)) /
          ((L ^ d : ℕ) : ℝ)) * restrictedFe d L U T μ μL b s Φe =
        phiE d L U T μ μL b s *
          ((∑ τ ∈ shifts, ∑ x : Torus d L, (gasPhiPrime O w τ x) ^ 2) / (shifts.card : ℝ)) := by
      rw [hΦe_min]
      have hc : ∀ a b : ℝ, (a / ((L ^ d : ℕ) : ℝ)) * (b * ((L ^ d : ℕ) : ℝ)) = b * a :=
        fun a b => by field_simp [hN.ne']
      exact hc _ _
    have hRestΞ : restrictedFe d L U T μ μL b s Ξ ≤
        avgFe + ((1 : ℝ) / (s : ℝ)) * max 0 (avgW - 3 * b * avgVol) +
        (((∑ τ ∈ shifts, ∑ x : Torus d L, (gasPhiPrime O w τ x) ^ 2) / (shifts.card : ℝ)) /
          ((L ^ d : ℕ) : ℝ)) * restrictedFe d L U T μ μL b s Φe +
        phiE d L U T μ μL b s *
          ((∑ τ ∈ shifts, ∑ x : Torus d L, (gasCutoff O w τ x) ^ 2) / (shifts.card : ℝ)) +
        pe + err L * ((L ^ d : ℕ) : ℝ) := by
      have h1 : restrictedFe d L U T μ μL b s Ξ =
          freeEnergyFunc d L U T μ μL Ξ +
            (((L ^ d : ℕ) : ℝ) / (s : ℝ)) * max 0 (heavyDensityFinite Ξ - 3 * b) := rfl
      have h2 : restrictedFe d L U T μ μL b s Φe =
          freeEnergyFunc d L U T μ μL Φe +
            (((L ^ d : ℕ) : ℝ) / (s : ℝ)) * max 0 (heavyDensityFinite Φe - 3 * b) := rfl
      rw [h1, h2, mul_add]
      linarith [hMix_le, hAvg_fe, hPen_le]
    rw [hRest_Φe] at hRestΞ
    have hSub : phiE d L U T μ μL b s * ((L ^ d : ℕ) : ℝ) -
        phiE d L U T μ μL b s *
          ((∑ τ ∈ shifts, ∑ x : Torus d L, (gasPhiPrime O w τ x) ^ 2) / (shifts.card : ℝ)) -
        phiE d L U T μ μL b s *
          ((∑ τ ∈ shifts, ∑ x : Torus d L, (gasCutoff O w τ x) ^ 2) / (shifts.card : ℝ)) =
        phiE d L U T μ μL b s * avgVol := by
      linarith [congr_arg (phiE d L U T μ μL b s * ·) hPartSum]
    linarith [hPhiE_le, hRestΞ, hSub]

end FalicovKimball
