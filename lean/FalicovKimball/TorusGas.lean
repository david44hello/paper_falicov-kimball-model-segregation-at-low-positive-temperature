/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import FalicovKimball.Defs.Model
public import FalicovKimball.SurfaceEnergy
public import FalicovKimball.ShearerAndIso

/-!
# Track A2: Finite-Torus Free Fermions, Lemmas 2.2, 2.3, and Coexistence Lemma 3.1

Proves:
- IMS localization formula `(2.4)` (`ims_localization`);
- Free-fermion variational reduction `(2.1)` (`freeEnergyFunc_ge_neg_finitePressure`,
  `exists_finitePressure_minimizer`);
- Free-gas diagonal identity `(2.5)` (`freeGasDM_diag_identity`) and pressure bounds;
- Finite-volume pressure convexity (`finitePressure_convex`);
- Lemma 2.2 (`lemma_2_2`), a priori bound `(3.4)` (`apriori_freeEnergy_lower`);
- Lemma 2.3 (`lemma_2_3`);
- Lemma 3.1 (`lemma_3_1`).
-/

@[expose] public section

namespace FalicovKimball

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! ### Helper Lemmas: `IsOneParticleDM`, Spectral `cfc`, Discrete Fourier Diagonalization -/

private lemma torusAdj_symm {d L : ℕ} {x y : Torus d L} (h : torusAdj x y) : torusAdj y x := by
  rcases h with ⟨j, hne, hdir⟩
  exact ⟨j, fun i hi => (hne i hi).symm, hdir.symm⟩

private lemma hoppingMatrix_isHermitian (d L : ℕ) : (hoppingMatrix d L).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, hoppingMatrix]
  by_cases h : torusAdj y x
  · have h' : torusAdj x y := torusAdj_symm h
    simp [h, h']
  · have h' : ¬ torusAdj x y := fun hxy => h (torusAdj_symm hxy)
    simp [h, h']

private lemma diagReal_isHermitian {ι : Type*} [DecidableEq ι] (φ : ι → ℝ) :
    (diagReal φ).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, diagReal, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; simp
  · have h' : x ≠ y := Ne.symm h
    simp [h, h']

private lemma projMatrix_isHermitian {ι : Type*} [DecidableEq ι] (B : Finset ι) :
    (projMatrix B).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, projMatrix, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; by_cases hy : y ∈ B <;> simp [hy]
  · have h' : x ≠ y := Ne.symm h
    simp [h, h']

private lemma posSemidef_diag_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℂ} (hΓ : Γ.PosSemidef) (x : ι) :
    0 ≤ (Γ x x).re := by
  have h := hΓ.re_dotProduct_nonneg (Pi.single x (1 : ℂ))
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h

private lemma isOneParticleDM_diag_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℂ} (hΓ : IsOneParticleDM Γ) (x : ι) :
    0 ≤ (Γ x x).re ∧ (Γ x x).re ≤ 1 := by
  refine ⟨posSemidef_diag_re_nonneg hΓ.1 x, ?_⟩
  have h1 := posSemidef_diag_re_nonneg hΓ.2 x
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h1
  linarith

private lemma isOneParticleDM_re_abs_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℂ} (hΓ : IsOneParticleDM Γ) (x y : ι) :
    |(Γ y x).re| ≤ 1 := by
  have hHerm : Γ.IsHermitian := hΓ.1.isHermitian
  have hxy : (Γ x y).re = (Γ y x).re := by
    have := congr_arg Complex.re (congr_fun (congr_fun hHerm y) x)
    simpa [Matrix.conjTranspose_apply] using this
  have hx := isOneParticleDM_diag_bounds hΓ x
  have hy := isOneParticleDM_diag_bounds hΓ y
  by_cases hEq : x = y
  · subst hEq
    rw [abs_of_nonneg hx.1]
    exact hx.2
  · have hplus := hΓ.1.re_dotProduct_nonneg (Pi.single x (1 : ℂ) + Pi.single y (1 : ℂ))
    have hminus := hΓ.1.re_dotProduct_nonneg (Pi.single x (1 : ℂ) - Pi.single y (1 : ℂ))
    have eval_quad : ∀ (s : ℂ), star s = s →
        (star (Pi.single x (1 : ℂ) + s • Pi.single y (1 : ℂ)) ⬝ᵥ
          Γ.mulVec (Pi.single x (1 : ℂ) + s • Pi.single y (1 : ℂ))) =
        Γ x x + s * Γ x y + s * Γ y x + s * s * Γ y y := by
      intro s hs
      simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
        Pi.star_apply, star_add, smul_eq_mul, mul_ite, mul_one, mul_zero]
      simp only [apply_ite star, star_one, star_zero, hs, mul_add, add_mul, Finset.sum_add_distrib,
        mul_ite, ite_mul, mul_zero, zero_mul, mul_one, one_mul, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hp : 0 ≤ (Γ x x).re + (Γ x y).re + (Γ y x).re + (Γ y y).re := by
      have hq := eval_quad 1 (by simp)
      simp only [one_smul, one_mul] at hq
      rw [hq] at hplus
      simpa [Complex.add_re] using hplus
    have hm : 0 ≤ (Γ x x).re - (Γ x y).re - (Γ y x).re + (Γ y y).re := by
      have hq := eval_quad (-1) (by simp)
      have hsub : Pi.single x (1 : ℂ) + (-1 : ℂ) • Pi.single y (1 : ℂ) =
          Pi.single x (1 : ℂ) - Pi.single y (1 : ℂ) := by
        ext z; simp [sub_eq_add_neg]
      rw [hsub] at hq
      rw [hq] at hminus
      simpa [Complex.add_re, Complex.neg_re, sub_eq_add_neg] using hminus
    rw [abs_le]
    constructor <;> linarith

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

/-- **IMS localization formula (eq. (2.4))**: for real functions `φ_i` with `∑ φ_i^2 = 1`
    and `0 ≤ Γ ≤ 1`, `|Tr(h Γ) - ∑_i Tr(h φ_i Γ φ_i)| ≤ ∑_i |∇φ_i|_1^2`. -/
theorem ims_localization {d L m : ℕ} [NeZero L] (hL : 3 ≤ L)
    (φ : Fin m → Torus d L → ℝ) (hsum : ∀ x : Torus d L, ∑ i : Fin m, (φ i x) ^ 2 = 1)
    (Γ : Matrix (Torus d L) (Torus d L) ℂ) (hΓ : IsOneParticleDM Γ) :
    |(hoppingMatrix d L * Γ).trace.re -
      ∑ i : Fin m, (hoppingMatrix d L * (diagReal (φ i) * Γ * diagReal (φ i))).trace.re| ≤
      ∑ i : Fin m, torusGradSq (φ i) := by
  have htr : (hoppingMatrix d L * Γ).trace.re =
      ∑ x : Torus d L, ∑ y : Torus d L, if torusAdj x y then -(Γ y x).re else 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, hoppingMatrix]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  have htri : ∀ i : Fin m,
      (hoppingMatrix d L * (diagReal (φ i) * Γ * diagReal (φ i))).trace.re =
      ∑ x : Torus d L, ∑ y : Torus d L,
        if torusAdj x y then -(φ i y * φ i x * (Γ y x).re) else 0 := by
    intro i
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, hoppingMatrix,
      diagReal, Matrix.diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h : torusAdj x y
    · simp only [h, ↓reduceIte, neg_mul, one_mul, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    · simp [h]
  rw [htr]
  simp_rw [htri]
  have hdiff :
      (∑ x : Torus d L, ∑ y : Torus d L, (if torusAdj x y then -(Γ y x).re else 0)) -
        (∑ i : Fin m, ∑ x : Torus d L, ∑ y : Torus d L,
          (if torusAdj x y then -(φ i y * φ i x * (Γ y x).re) else 0)) =
      ∑ i : Fin m, (1 / 2 : ℝ) * ∑ x : Torus d L, ∑ y : Torus d L,
        (if torusAdj x y then -((φ i x - φ i y) ^ 2 * (Γ y x).re) else 0) := by
    have hpt : ∀ x y : Torus d L,
        (1 : ℝ) - ∑ i : Fin m, φ i y * φ i x =
        (1 / 2 : ℝ) * ∑ i : Fin m, (φ i x - φ i y) ^ 2 := by
      intro x y
      have hx := hsum x
      have hy := hsum y
      have : ∑ i : Fin m, (φ i x - φ i y) ^ 2 =
          (∑ i : Fin m, (φ i x) ^ 2) + (∑ i : Fin m, (φ i y) ^ 2) -
          2 * ∑ i : Fin m, φ i y * φ i x := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [this, hx, hy]
      ring
    have hswap1 :
        (∑ i : Fin m, ∑ x : Torus d L, ∑ y : Torus d L,
          (if torusAdj x y then -(φ i y * φ i x * (Γ y x).re) else 0)) =
        ∑ x : Torus d L, ∑ y : Torus d L, ∑ i : Fin m,
          (if torusAdj x y then -(φ i y * φ i x * (Γ y x).re) else 0) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    calc (∑ x : Torus d L, ∑ y : Torus d L, (if torusAdj x y then -(Γ y x).re else 0)) -
          (∑ i : Fin m, ∑ x : Torus d L, ∑ y : Torus d L,
            (if torusAdj x y then -(φ i y * φ i x * (Γ y x).re) else 0))
        = ∑ x : Torus d L, ∑ y : Torus d L,
            ((if torusAdj x y then -(Γ y x).re else 0) -
              ∑ i : Fin m, (if torusAdj x y then -(φ i y * φ i x * (Γ y x).re) else 0)) := by
          rw [hswap1]
          simp_rw [← Finset.sum_sub_distrib]
      _ = ∑ x : Torus d L, ∑ y : Torus d L,
            ∑ i : Fin m, (1 / 2 : ℝ) *
              (if torusAdj x y then -((φ i x - φ i y) ^ 2 * (Γ y x).re) else 0) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          by_cases h : torusAdj x y
          · simp only [h, ↓reduceIte, ← Finset.mul_sum, Finset.sum_neg_distrib]
            have h1 := hpt x y
            have h2 : ∑ i : Fin m, φ i y * φ i x * (Γ y x).re =
                (∑ i : Fin m, φ i y * φ i x) * (Γ y x).re := (Finset.sum_mul ..).symm
            have h3 : ∑ i : Fin m, (φ i x - φ i y) ^ 2 * (Γ y x).re =
                (∑ i : Fin m, (φ i x - φ i y) ^ 2) * (Γ y x).re := (Finset.sum_mul ..).symm
            rw [h2, h3]
            calc -(Γ y x).re - -((∑ i : Fin m, φ i y * φ i x) * (Γ y x).re)
                = -(((1 : ℝ) - ∑ i : Fin m, φ i y * φ i x) * (Γ y x).re) := by ring
              _ = -(((1 / 2 : ℝ) * ∑ i : Fin m, (φ i x - φ i y) ^ 2) * (Γ y x).re) := by rw [h1]
              _ = (1 / 2 : ℝ) * -((∑ i : Fin m, (φ i x - φ i y) ^ 2) * (Γ y x).re) := by ring
          · simp [h]
      _ = ∑ i : Fin m, (1 / 2 : ℝ) * ∑ x : Torus d L, ∑ y : Torus d L,
            (if torusAdj x y then -((φ i x - φ i y) ^ 2 * (Γ y x).re) else 0) := by
          have hswap : ∀ f : Torus d L → Torus d L → Fin m → ℝ,
              ∑ x, ∑ y, ∑ i, f x y i = ∑ i, ∑ x, ∑ y, f x y i := by
            intro f
            calc ∑ x, ∑ y, ∑ i, f x y i
                = ∑ x, ∑ i, ∑ y, f x y i :=
                  Finset.sum_congr rfl fun x _ => Finset.sum_comm
              _ = ∑ i, ∑ x, ∑ y, f x y i := Finset.sum_comm
          rw [hswap]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [Finset.mul_sum]
  rw [hdiff]
  calc |∑ i : Fin m, (1 / 2 : ℝ) * ∑ x : Torus d L, ∑ y : Torus d L,
          if torusAdj x y then -((φ i x - φ i y) ^ 2 * (Γ y x).re) else 0|
      ≤ ∑ i : Fin m, |(1 / 2 : ℝ) * ∑ x : Torus d L, ∑ y : Torus d L,
          if torusAdj x y then -((φ i x - φ i y) ^ 2 * (Γ y x).re) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m, torusGradSq (φ i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        unfold torusGradSq
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc |∑ x : Torus d L, ∑ y : Torus d L,
                if torusAdj x y then -((φ i x - φ i y) ^ 2 * (Γ y x).re) else 0|
            ≤ ∑ x : Torus d L, |∑ y : Torus d L,
                if torusAdj x y then -((φ i x - φ i y) ^ 2 * (Γ y x).re) else 0| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x : Torus d L, ∑ y : Torus d L,
                |if torusAdj x y then -((φ i x - φ i y) ^ 2 * (Γ y x).re) else 0| :=
              Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x : Torus d L, ∑ y : Torus d L,
                if torusAdj x y then (φ i x - φ i y) ^ 2 else 0 := by
              refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
              by_cases h : torusAdj x y
              · simp only [h, ↓reduceIte, abs_neg, abs_mul,
                  abs_of_nonneg (sq_nonneg (φ i x - φ i y))]
                have hb := isOneParticleDM_re_abs_le_one hΓ x y
                nlinarith [sq_nonneg (φ i x - φ i y)]
              · simp [h]

/-! ### Free-Fermion Variational Principle (eq. (2.1)) and Finite-Volume Pressure Convexity -/

private lemma binEnt_zero : binEnt 0 = 0 := by
  simp [binEnt]

private lemma binEnt_one : binEnt 1 = 0 := by
  simp [binEnt]

private lemma binEnt_concaveOn : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) binEnt := by
  have h1 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun u : ℝ => -(u * Real.log u)) := by
    have hc : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun u : ℝ => u * Real.log u) :=
      Real.convexOn_mul_log.subset (fun x hx => hx.1) (convex_Icc 0 1)
    exact hc.neg
  have h2 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun u : ℝ => -((1 - u) * Real.log (1 - u))) := by
    have hc : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun u : ℝ => (1 - u) * Real.log (1 - u)) := by
      refine ⟨convex_Icc 0 1, ?_⟩
      intro x hx y hy a b ha hb hab
      have hx' : 1 - x ∈ Set.Ici (0 : ℝ) := by simp [Set.mem_Ici]; linarith [hx.2]
      have hy' : 1 - y ∈ Set.Ici (0 : ℝ) := by simp [Set.mem_Ici]; linarith [hy.2]
      have hcomb : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by
        calc 1 - (a * x + b * y) = (a + b) * 1 - (a * x + b * y) := by rw [hab, one_mul]
          _ = a * (1 - x) + b * (1 - y) := by ring
      simpa [smul_eq_mul, hcomb] using Real.convexOn_mul_log.2 hx' hy' ha hb hab
    exact hc.neg
  have hsum := h1.add h2
  convert hsum using 1
  ext u
  simp only [Pi.add_apply, binEnt]
  ring

private lemma kl_bernoulli_nonneg {d g : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hg0 : 0 < g) (hg1 : g < 1) :
    0 ≤ d * Real.log d + (1 - d) * Real.log (1 - d) -
      d * Real.log g - (1 - d) * Real.log (1 - g) := by
  have h1mg : 0 < 1 - g := sub_pos.mpr hg1
  by_cases h0 : d = 0
  · subst h0
    simp only [zero_mul, sub_zero, one_mul, zero_add, Real.log_one, mul_zero]
    have hlog : Real.log (1 - g) ≤ 0 := Real.log_nonpos (le_of_lt h1mg) (by linarith)
    linarith
  · by_cases h1 : d = 1
    · subst h1
      simp only [one_mul, sub_self, zero_mul, add_zero, sub_zero, Real.log_one, mul_zero]
      have hlog : Real.log g ≤ 0 := Real.log_nonpos (le_of_lt hg0) (le_of_lt hg1)
      linarith
    · have hd0' : 0 < d := lt_of_le_of_ne hd0 (Ne.symm h0)
      have hd1' : 0 < 1 - d := sub_pos.mpr (lt_of_le_of_ne hd1 h1)
      have hl1 : Real.log (g / d) ≤ g / d - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hg0 hd0')
      have hl2 : Real.log ((1 - g) / (1 - d)) ≤ (1 - g) / (1 - d) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos h1mg hd1')
      rw [Real.log_div (ne_of_gt hg0) (ne_of_gt hd0')] at hl1
      rw [Real.log_div (ne_of_gt h1mg) (ne_of_gt hd1')] at hl2
      have hm1 : d * (Real.log g - Real.log d) ≤ g - d := by
        have := mul_le_mul_of_nonneg_left hl1 (le_of_lt hd0')
        have hr : d * (g / d - 1) = g - d := by field_simp [ne_of_gt hd0']
        linarith
      have hm2 : (1 - d) * (Real.log (1 - g) - Real.log (1 - d)) ≤ (1 - g) - (1 - d) := by
        have := mul_le_mul_of_nonneg_left hl2 (le_of_lt hd1')
        have hr : (1 - d) * ((1 - g) / (1 - d) - 1) = (1 - g) - (1 - d) := by
          field_simp [ne_of_gt hd1']
        linarith
      linarith

private lemma scalar_fermi_variational {T : ℝ} (hT : 0 < T) (e μ d : ℝ)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    -T * Real.log (1 + Real.exp (-(e - μ) / T)) ≤ (e - μ) * d - T * binEnt d := by
  let g : ℝ := (1 + Real.exp ((e - μ) / T))⁻¹
  have hexp : 0 < Real.exp ((e - μ) / T) := Real.exp_pos _
  have hdenom : 0 < 1 + Real.exp ((e - μ) / T) := by linarith
  have hg0 : 0 < g := inv_pos.mpr hdenom
  have hg1 : g < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h1mg : 1 - g = Real.exp ((e - μ) / T) * g := by
    dsimp [g]; field_simp [ne_of_gt hdenom]; ring
  have hlog1 : Real.log (1 - g) = (e - μ) / T + Real.log g := by
    rw [h1mg, Real.log_mul (ne_of_gt hexp) (ne_of_gt hg0), Real.log_exp]
  have hlogg : Real.log g = -Real.log (1 + Real.exp ((e - μ) / T)) := by
    dsimp [g]; rw [Real.log_inv]
  have hlog_neg : Real.log (1 + Real.exp (-(e - μ) / T)) =
      -(e - μ) / T + Real.log (1 + Real.exp ((e - μ) / T)) := by
    have hprod : 1 + Real.exp (-(e - μ) / T) =
        Real.exp (-(e - μ) / T) * (1 + Real.exp ((e - μ) / T)) := by
      rw [mul_add, mul_one, ← Real.exp_add]
      have : -(e - μ) / T + (e - μ) / T = 0 := by ring
      rw [this, Real.exp_zero, add_comm]
    rw [hprod, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hdenom), Real.log_exp]
  have hkl := kl_bernoulli_nonneg hd0 hd1 hg0 hg1
  have hTkl : 0 ≤ T * (d * Real.log d + (1 - d) * Real.log (1 - d) -
      d * Real.log g - (1 - d) * Real.log (1 - g)) :=
    mul_nonneg (le_of_lt hT) hkl
  have hid : (e - μ) * d - T * binEnt d - (-T * Real.log (1 + Real.exp (-(e - μ) / T))) =
      T * (d * Real.log d + (1 - d) * Real.log (1 - d) -
        d * Real.log g - (1 - d) * Real.log (1 - g)) := by
    unfold binEnt
    rw [hlog1, hlogg, hlog_neg]
    field_simp [ne_of_gt hT]
    ring
  linarith

private lemma scalar_fermi_eq {T : ℝ} (hT : 0 < T) (e μ : ℝ) :
    let g : ℝ := (1 + Real.exp ((e - μ) / T))⁻¹
    (e - μ) * g - T * binEnt g = -T * Real.log (1 + Real.exp (-(e - μ) / T)) := by
  intro g
  have hexp : 0 < Real.exp ((e - μ) / T) := Real.exp_pos _
  have hdenom : 0 < 1 + Real.exp ((e - μ) / T) := by linarith
  have hg0 : 0 < g := inv_pos.mpr hdenom
  have h1mg : 1 - g = Real.exp ((e - μ) / T) * g := by
    dsimp [g]; field_simp [ne_of_gt hdenom]; ring
  have hlog1 : Real.log (1 - g) = (e - μ) / T + Real.log g := by
    rw [h1mg, Real.log_mul (ne_of_gt hexp) (ne_of_gt hg0), Real.log_exp]
  have hlogg : Real.log g = -Real.log (1 + Real.exp ((e - μ) / T)) := by
    dsimp [g]; rw [Real.log_inv]
  have hlog_neg : Real.log (1 + Real.exp (-(e - μ) / T)) =
      -(e - μ) / T + Real.log (1 + Real.exp ((e - μ) / T)) := by
    have hprod : 1 + Real.exp (-(e - μ) / T) =
        Real.exp (-(e - μ) / T) * (1 + Real.exp ((e - μ) / T)) := by
      rw [mul_add, mul_one, ← Real.exp_add]
      have : -(e - μ) / T + (e - μ) / T = 0 := by ring
      rw [this, Real.exp_zero, add_comm]
    rw [hprod, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hdenom), Real.log_exp]
  unfold binEnt
  rw [hlog1, hlogg, hlog_neg]
  field_simp [ne_of_gt hT]
  ring

private lemma trace_unitary_diagonal_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU1 : Uᴴ * U = 1) (d : ι → ℝ) :
    ((U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ).trace).re = ∑ i : ι, d i := by
  have htr : (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ).trace =
      (Matrix.diagonal (fun i => (d i : ℂ))).trace := by
    rw [Matrix.trace_mul_cycle, hU1, Matrix.one_mul]
  rw [htr, Matrix.trace_diagonal, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re (d i)

private lemma trBinEnt_le_sum_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : IsOneParticleDM M) :
    trBinEnt M ≤ ∑ i : ι, binEnt (M i i).re := by
  have hHerm : M.IsHermitian := hM.1.isHermitian
  set V : Matrix ι ι ℂ := (hHerm.eigenvectorUnitary : Matrix ι ι ℂ)
  have hV1 : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using hHerm.eigenvectorUnitary.2.1
  have hV2 : V * Vᴴ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using hHerm.eigenvectorUnitary.2.2
  have hspec : M = V * Matrix.diagonal (fun j => (hHerm.eigenvalues j : ℂ)) * Vᴴ := by
    simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hHerm.spectral_theorem
  have hev0 : ∀ j : ι, 0 ≤ hHerm.eigenvalues j := fun j =>
    (hHerm.posSemidef_iff_eigenvalues_nonneg.mp hM.1) j
  have hev1 : ∀ j : ι, hHerm.eigenvalues j ≤ 1 := by
    intro j
    have h1M : 1 - M = V * Matrix.diagonal (fun k => ((1 - hHerm.eigenvalues k : ℝ) : ℂ)) * Vᴴ := by
      calc 1 - M
          = V * (1 : Matrix ι ι ℂ) * Vᴴ -
              V * Matrix.diagonal (fun k => (hHerm.eigenvalues k : ℂ)) * Vᴴ := by
            rw [Matrix.mul_one, hV2, ← hspec]
        _ = V * (1 - Matrix.diagonal (fun k => (hHerm.eigenvalues k : ℂ))) * Vᴴ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = _ := by
            congr 2; ext a b; by_cases h : a = b <;> simp [h]
    have hD_psd : (Matrix.diagonal (fun k => ((1 - hHerm.eigenvalues k : ℝ) : ℂ))).PosSemidef := by
      have hconj := hM.2.conjTranspose_mul_mul_same V
      have heq : Vᴴ * (1 - M) * V = Matrix.diagonal (fun k => ((1 - hHerm.eigenvalues k : ℝ) : ℂ)) := by
        rw [h1M]
        calc Vᴴ * (V * Matrix.diagonal (fun k => ((1 - hHerm.eigenvalues k : ℝ) : ℂ)) * Vᴴ) * V
            = (Vᴴ * V) * Matrix.diagonal (fun k => ((1 - hHerm.eigenvalues k : ℝ) : ℂ)) * (Vᴴ * V) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hV1, Matrix.one_mul, Matrix.mul_one]
      rwa [heq] at hconj
    have hj := posSemidef_diag_re_nonneg hD_psd j
    simp only [Matrix.diagonal_apply_eq, Complex.ofReal_re] at hj
    linarith
  have htr : trBinEnt M = ∑ j : ι, binEnt (hHerm.eigenvalues j) := by
    unfold trBinEnt opBinEnt
    rw [cfc_eq_unitary_diagonal hHerm hHerm.eigenvalues hV1 hV2 hspec binEnt]
    exact trace_unitary_diagonal_re V hV1 (fun j => binEnt (hHerm.eigenvalues j))
  let w : ι → ι → ℝ := fun i j => (V i j * star (V i j)).re
  have hw0 : ∀ i j, 0 ≤ w i j := by
    intro i j
    dsimp [w]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
    nlinarith [sq_nonneg (V i j).re, sq_nonneg (V i j).im]
  have hw_row : ∀ i, ∑ j : ι, w i j = 1 := by
    intro i
    have h := congr_arg Complex.re (congr_fun (congr_fun hV2 i) i)
    simpa [w, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum] using h
  have hw_col : ∀ j, ∑ i : ι, w i j = 1 := by
    intro j
    have h := congr_arg Complex.re (congr_fun (congr_fun hV1 j) j)
    have hswap : ∀ i : ι, (star (V i j) * V i j).re = w i j := by
      intro i; dsimp [w]; rw [mul_comm]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.re_sum, Complex.one_re] at h
    rwa [Finset.sum_congr rfl fun i _ => hswap i] at h
  have hdiag : ∀ i, (M i i).re = ∑ j : ι, w i j * hHerm.eigenvalues j := by
    intro i
    have h := congr_arg Complex.re (congr_fun (congr_fun hspec i) i)
    rw [h]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmul : V i j * (hHerm.eigenvalues j : ℂ) * star (V i j) =
        (V i j * star (V i j)) * (hHerm.eigenvalues j : ℂ) := by ring
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [htr]
  calc ∑ j : ι, binEnt (hHerm.eigenvalues j)
      = ∑ j : ι, (∑ i : ι, w i j) * binEnt (hHerm.eigenvalues j) := by
        refine Finset.sum_congr rfl fun j _ => by rw [hw_col j, one_mul]
    _ = ∑ i : ι, ∑ j : ι, w i j * binEnt (hHerm.eigenvalues j) := by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
    _ ≤ ∑ i : ι, binEnt (M i i).re := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hdiag i]
        simpa [smul_eq_mul] using
          binEnt_concaveOn.le_map_sum (t := Finset.univ) (w := fun j => w i j)
            (p := hHerm.eigenvalues)
            (fun j _ => hw0 i j) (hw_row i)
            (fun j _ => ⟨hev0 j, hev1 j⟩)

private lemma matrix_fermi_variational {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H Γ : Matrix ι ι ℂ} (hH : H.IsHermitian) (hΓ : IsOneParticleDM Γ)
    {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    -T * (cfc (fun e : ℝ => Real.log (1 + Real.exp (-(e - μ) / T))) H).trace.re ≤
      ((H - (μ : ℂ) • (1 : Matrix ι ι ℂ)) * Γ).trace.re - T * trBinEnt Γ := by
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using hH.eigenvectorUnitary.2.1
  have hU2 : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using hH.eigenvectorUnitary.2.2
  have hspec : H = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  set M : Matrix ι ι ℂ := Uᴴ * Γ * U
  have hM : IsOneParticleDM M := by
    constructor
    · exact hΓ.1.conjTranspose_mul_mul_same U
    · have h1M : 1 - M = Uᴴ * (1 - Γ) * U := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU1]
      rw [h1M]
      exact hΓ.2.conjTranspose_mul_mul_same U
  have htr_ent : trBinEnt M = trBinEnt Γ := by
    have hΓ_herm : Γ.IsHermitian := hΓ.1.isHermitian
    set V : Matrix ι ι ℂ := (hΓ_herm.eigenvectorUnitary : Matrix ι ι ℂ)
    have hV1 : Vᴴ * V = 1 := by
      simpa [V, Matrix.star_eq_conjTranspose] using hΓ_herm.eigenvectorUnitary.2.1
    have hV2 : V * Vᴴ = 1 := by
      simpa [V, Matrix.star_eq_conjTranspose] using hΓ_herm.eigenvectorUnitary.2.2
    have hΓspec : Γ = V * Matrix.diagonal (fun j => (hΓ_herm.eigenvalues j : ℂ)) * Vᴴ := by
      simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hΓ_herm.spectral_theorem
    set W : Matrix ι ι ℂ := Uᴴ * V
    have hW1 : Wᴴ * W = 1 := by
      calc Wᴴ * W = Vᴴ * (U * Uᴴ) * V := by simp [W, Matrix.mul_assoc]
        _ = 1 := by rw [hU2, Matrix.mul_one, hV1]
    have hW2 : W * Wᴴ = 1 := by
      calc W * Wᴴ = Uᴴ * (V * Vᴴ) * U := by simp [W, Matrix.mul_assoc]
        _ = 1 := by rw [hV2, Matrix.mul_one, hU1]
    have hMspec : M = W * Matrix.diagonal (fun j => (hΓ_herm.eigenvalues j : ℂ)) * Wᴴ := by
      calc M = Uᴴ * (V * Matrix.diagonal (fun j => (hΓ_herm.eigenvalues j : ℂ)) * Vᴴ) * U := by
            rw [← hΓspec]
        _ = W * Matrix.diagonal (fun j => (hΓ_herm.eigenvalues j : ℂ)) * Wᴴ := by
            simp [W, Matrix.mul_assoc]
    unfold trBinEnt opBinEnt
    rw [cfc_eq_unitary_diagonal hM.1.isHermitian hΓ_herm.eigenvalues hW1 hW2 hMspec binEnt,
      cfc_eq_unitary_diagonal hΓ_herm hΓ_herm.eigenvalues hV1 hV2 hΓspec binEnt,
      trace_unitary_diagonal_re W hW1, trace_unitary_diagonal_re V hV1]
  have htr_en : ((H - (μ : ℂ) • (1 : Matrix ι ι ℂ)) * Γ).trace.re =
      ∑ i : ι, (hH.eigenvalues i - μ) * (M i i).re := by
    have hHmu : H - (μ : ℂ) • (1 : Matrix ι ι ℂ) =
        U * Matrix.diagonal (fun i => ((hH.eigenvalues i - μ : ℝ) : ℂ)) * Uᴴ := by
      calc H - (μ : ℂ) • (1 : Matrix ι ι ℂ)
          = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ -
              U * ((μ : ℂ) • (1 : Matrix ι ι ℂ)) * Uᴴ := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU2, ← hspec]
        _ = U * (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) -
              (μ : ℂ) • (1 : Matrix ι ι ℂ)) * Uᴴ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = _ := by
            congr 2; ext a b; by_cases h : a = b <;> simp [h]
    rw [hHmu]
    have hcyc : ((U * Matrix.diagonal (fun i => ((hH.eigenvalues i - μ : ℝ) : ℂ)) * Uᴴ) * Γ).trace =
        (Matrix.diagonal (fun i => ((hH.eigenvalues i - μ : ℝ) : ℂ)) * M).trace := by
      calc ((U * Matrix.diagonal (fun i => ((hH.eigenvalues i - μ : ℝ) : ℂ)) * Uᴴ) * Γ).trace
          = (U * (Matrix.diagonal (fun i => ((hH.eigenvalues i - μ : ℝ) : ℂ)) * (Uᴴ * Γ))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i => ((hH.eigenvalues i - μ : ℝ) : ℂ)) * (Uᴴ * Γ) * U).trace := by
            rw [Matrix.trace_mul_comm]
        _ = _ := by simp only [M, Matrix.mul_assoc]
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hlogZ : (cfc (fun e : ℝ => Real.log (1 + Real.exp (-(e - μ) / T))) H).trace.re =
      ∑ i : ι, Real.log (1 + Real.exp (-(hH.eigenvalues i - μ) / T)) := by
    rw [cfc_eq_unitary_diagonal hH hH.eigenvalues hU1 hU2 hspec]
    exact trace_unitary_diagonal_re U hU1 _
  rw [hlogZ, htr_en, ← htr_ent]
  have hent := trBinEnt_le_sum_diag hM
  have hT_ent : T * trBinEnt M ≤ T * ∑ i : ι, binEnt (M i i).re :=
    mul_le_mul_of_nonneg_left hent (le_of_lt hT)
  have hsum : ∑ i : ι, (-T * Real.log (1 + Real.exp (-(hH.eigenvalues i - μ) / T))) ≤
      ∑ i : ι, ((hH.eigenvalues i - μ) * (M i i).re - T * binEnt (M i i).re) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hd := isOneParticleDM_diag_bounds hM i
    exact scalar_fermi_variational hT (hH.eigenvalues i) μ (M i i).re hd.1 hd.2
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  linarith

private lemma matrix_fermi_minimizer {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    let Γ := cfc (fun e : ℝ => (1 + Real.exp ((e - μ) / T))⁻¹) H
    IsOneParticleDM Γ ∧
    ((H - (μ : ℂ) • (1 : Matrix ι ι ℂ)) * Γ).trace.re - T * trBinEnt Γ =
      -T * (cfc (fun e : ℝ => Real.log (1 + Real.exp (-(e - μ) / T))) H).trace.re := by
  intro Γ
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using hH.eigenvectorUnitary.2.1
  have hU2 : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using hH.eigenvectorUnitary.2.2
  have hspec : H = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  let g : ℝ → ℝ := fun e => (1 + Real.exp ((e - μ) / T))⁻¹
  have hg_mem : ∀ e : ℝ, 0 < g e ∧ g e < 1 := fun e =>
    ⟨inv_pos.mpr (by linarith [Real.exp_pos ((e - μ) / T)]),
      inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos ((e - μ) / T)])⟩
  have hΓ_eq : Γ = U * Matrix.diagonal (fun i => (g (hH.eigenvalues i) : ℂ)) * Uᴴ :=
    cfc_eq_unitary_diagonal hH hH.eigenvalues hU1 hU2 hspec g
  have hΓ_herm : Γ.IsHermitian := by
    rw [hΓ_eq]
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext a b
    simp only [Matrix.diagonal_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  have hDM : IsOneParticleDM Γ := by
    constructor
    · rw [hΓ_eq]
      have hD : (Matrix.diagonal (fun i => (g (hH.eigenvalues i) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro i; exact_mod_cast le_of_lt (hg_mem _).1
      exact hD.mul_mul_conjTranspose_same U
    · have h1sub : 1 - Γ = U * Matrix.diagonal (fun i => ((1 - g (hH.eigenvalues i)) : ℂ)) * Uᴴ := by
        rw [hΓ_eq]
        calc 1 - U * Matrix.diagonal (fun i => (g (hH.eigenvalues i) : ℂ)) * Uᴴ
            = U * (1 : Matrix ι ι ℂ) * Uᴴ -
                U * Matrix.diagonal (fun i => (g (hH.eigenvalues i) : ℂ)) * Uᴴ := by
              rw [Matrix.mul_one, hU2]
          _ = U * (1 - Matrix.diagonal (fun i => (g (hH.eigenvalues i) : ℂ))) * Uᴴ := by
              rw [Matrix.mul_sub, Matrix.sub_mul]
          _ = _ := by congr 2; ext a b; by_cases h : a = b <;> simp [h]
      rw [h1sub]
      have hD : (Matrix.diagonal (fun i => ((1 - g (hH.eigenvalues i)) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro i; exact_mod_cast le_of_lt (sub_pos.mpr (hg_mem _).2)
      exact hD.mul_mul_conjTranspose_same U
  refine ⟨hDM, ?_⟩
  have htr_ent : trBinEnt Γ = ∑ i : ι, binEnt (g (hH.eigenvalues i)) := by
    unfold trBinEnt opBinEnt
    rw [cfc_eq_unitary_diagonal hΓ_herm (fun i => g (hH.eigenvalues i)) hU1 hU2 hΓ_eq binEnt]
    exact trace_unitary_diagonal_re U hU1 _
  have htr_en : ((H - (μ : ℂ) • (1 : Matrix ι ι ℂ)) * Γ).trace.re =
      ∑ i : ι, (hH.eigenvalues i - μ) * g (hH.eigenvalues i) := by
    have hHmu : H - (μ : ℂ) • (1 : Matrix ι ι ℂ) =
        U * Matrix.diagonal (fun i => ((hH.eigenvalues i - μ : ℝ) : ℂ)) * Uᴴ := by
      calc H - (μ : ℂ) • (1 : Matrix ι ι ℂ)
          = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ -
              U * ((μ : ℂ) • (1 : Matrix ι ι ℂ)) * Uᴴ := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU2, ← hspec]
        _ = U * (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) -
              (μ : ℂ) • (1 : Matrix ι ι ℂ)) * Uᴴ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = _ := by congr 2; ext a b; by_cases h : a = b <;> simp [h]
    rw [hHmu, hΓ_eq]
    have hprod : (U * Matrix.diagonal (fun i => ((hH.eigenvalues i - μ : ℝ) : ℂ)) * Uᴴ) *
        (U * Matrix.diagonal (fun i => (g (hH.eigenvalues i) : ℂ)) * Uᴴ) =
        U * Matrix.diagonal (fun i => (((hH.eigenvalues i - μ) * g (hH.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
      calc _ = U * Matrix.diagonal (fun i => ((hH.eigenvalues i - μ : ℝ) : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (g (hH.eigenvalues i) : ℂ)) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => ((hH.eigenvalues i - μ : ℝ) : ℂ)) *
            Matrix.diagonal (fun i => (g (hH.eigenvalues i) : ℂ))) * Uᴴ := by
            rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext a b; by_cases h : a = b <;> simp [h]
    rw [hprod]
    exact trace_unitary_diagonal_re U hU1 _
  have hlogZ : (cfc (fun e : ℝ => Real.log (1 + Real.exp (-(e - μ) / T))) H).trace.re =
      ∑ i : ι, Real.log (1 + Real.exp (-(hH.eigenvalues i - μ) / T)) := by
    rw [cfc_eq_unitary_diagonal hH hH.eigenvalues hU1 hU2 hspec]
    exact trace_unitary_diagonal_re U hU1 _
  rw [htr_en, htr_ent, hlogZ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa [g] using scalar_fermi_eq hT (hH.eigenvalues i) μ

private lemma restrictedHopping_isHermitian (d L : ℕ) (W : Finset (Torus d L)) :
    (restrictedHopping d L W).IsHermitian := by
  ext x y
  have h := congr_fun (congr_fun (hoppingMatrix_isHermitian d L) x.1) y.1
  simpa [restrictedHopping, Matrix.conjTranspose_apply] using h

private lemma hopping_plus_proj_isHermitian (d L : ℕ) (u : ℝ) (W : Finset (Torus d L)) :
    (hoppingMatrix d L + (u : ℂ) • projMatrix W).IsHermitian := by
  have h1 := hoppingMatrix_isHermitian d L
  have h2 := projMatrix_isHermitian W
  ext x y
  have h1' := congr_fun (congr_fun h1 x) y
  have h2' := congr_fun (congr_fun h2 x) y
  simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    star_add, star_mul', Complex.star_def, Complex.conj_ofReal] at h1' h2' ⊢
  rw [h1', h2']

private lemma sum_compl_eq_subtype {α : Type*} [Fintype α] [DecidableEq α] {M : Type*}
    [AddCommMonoid M] (W : Finset α) (f : α → M) (hf : ∀ x ∈ W, f x = 0) :
    ∑ x : α, f x = ∑ a : {x : α // x ∉ W}, f a.1 := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun z : α => z ∉ W)) (fun z => by simp)]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
  exact hf x (by by_contra h; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

/-- Extend a matrix on `{x // x ∉ W}` to `Torus d L` by zero on `W`. -/
private def extendByZero {d L : ℕ} (W : Finset (Torus d L))
    (A : Matrix {x : Torus d L // x ∉ W} {x : Torus d L // x ∉ W} ℂ) :
    Matrix (Torus d L) (Torus d L) ℂ :=
  fun x y => if hx : x ∉ W then if hy : y ∉ W then A ⟨x, hx⟩ ⟨y, hy⟩ else 0 else 0

private lemma trBinEnt_extendByZero {d L : ℕ} [NeZero L] (W : Finset (Torus d L))
    {A : Matrix {x : Torus d L // x ∉ W} {x : Torus d L // x ∉ W} ℂ} (hA : A.IsHermitian) :
    trBinEnt (extendByZero W A) = trBinEnt A := by
  set V : Matrix {x : Torus d L // x ∉ W} {x : Torus d L // x ∉ W} ℂ :=
    (hA.eigenvectorUnitary : Matrix {x : Torus d L // x ∉ W} {x : Torus d L // x ∉ W} ℂ)
  have hV1 : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using hA.eigenvectorUnitary.2.1
  have hV2 : V * Vᴴ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using hA.eigenvectorUnitary.2.2
  have hspec : A = V * Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) * Vᴴ := by
    simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hA.spectral_theorem
  let U : Matrix (Torus d L) (Torus d L) ℂ := Matrix.of fun x y =>
    if hx : x ∉ W then
      if hy : y ∉ W then V ⟨x, hx⟩ ⟨y, hy⟩ else 0
    else
      if x = y then 1 else 0
  let ev : Torus d L → ℝ := fun x => if hx : x ∉ W then hA.eigenvalues ⟨x, hx⟩ else 0
  have hU_cross : ∀ a b : Torus d L, (a ∈ W ∧ b ∉ W) ∨ (a ∉ W ∧ b ∈ W) → U a b = 0 := by
    rintro a b (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · have hne : a ≠ b := fun h => hb (h ▸ ha)
      simp [U, ha, hne]
    · simp [U, ha, hb]
  have hU1 : Uᴴ * U = 1 := by
    ext x y
    change (∑ z : Torus d L, star (U z x) * U z y) = if x = y then 1 else 0
    by_cases hx : x ∉ W <;> by_cases hy : y ∉ W
    · have hsum : ∑ z : Torus d L, star (U z x) * U z y =
          ∑ z : {z : Torus d L // z ∉ W}, star (V z ⟨x, hx⟩) * V z ⟨y, hy⟩ := by
        rw [sum_compl_eq_subtype W (fun z => star (U z x) * U z y)
          (fun z hz => by rw [hU_cross z x (Or.inl ⟨hz, hx⟩), star_zero, zero_mul])]
        refine Finset.sum_congr rfl fun z _ => by simp [U, hx, hy, z.2]
      rw [hsum]
      have h := congr_fun (congr_fun hV1 ⟨x, hx⟩) ⟨y, hy⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Subtype.mk.injEq] at h
      exact h
    · have hy' : y ∈ W := by by_contra h; exact hy h
      have hne : x ≠ y := fun h => hx (h ▸ hy')
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : z ∈ W
      · rw [hU_cross z x (Or.inl ⟨hz, hx⟩), star_zero, zero_mul]
      · rw [hU_cross z y (Or.inr ⟨hz, hy'⟩), mul_zero]
    · have hx' : x ∈ W := by by_contra h; exact hx h
      have hne : x ≠ y := fun h => hy (h ▸ hx')
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : z ∈ W
      · rw [hU_cross z y (Or.inl ⟨hz, hy⟩), mul_zero]
      · rw [hU_cross z x (Or.inr ⟨hz, hx'⟩), star_zero, zero_mul]
    · have hx' : x ∈ W := by by_contra h; exact hx h
      have hy' : y ∈ W := by by_contra h; exact hy h
      have hterm : ∀ z : Torus d L, star (U z x) * U z y =
          if z = x then if x = y then 1 else 0 else 0 := by
        intro z
        by_cases hzx : z = x
        · subst hzx
          by_cases hxy : z = y
          · subst hxy; simp [U, hx']
          · simp [U, hx', hxy]
        · by_cases hz : z ∈ W
          · simp [U, hz, hzx]
          · rw [hU_cross z x (Or.inr ⟨hz, hx'⟩), star_zero, zero_mul, if_neg hzx]
      rw [Finset.sum_congr rfl fun z _ => hterm z]
      simp [Finset.sum_ite_eq']
  have hU2 : U * Uᴴ = 1 := by
    ext x y
    change (∑ z : Torus d L, U x z * star (U y z)) = if x = y then 1 else 0
    by_cases hx : x ∉ W <;> by_cases hy : y ∉ W
    · have hsum : ∑ z : Torus d L, U x z * star (U y z) =
          ∑ z : {z : Torus d L // z ∉ W}, V ⟨x, hx⟩ z * star (V ⟨y, hy⟩ z) := by
        rw [sum_compl_eq_subtype W (fun z => U x z * star (U y z))
          (fun z hz => by rw [hU_cross x z (Or.inr ⟨hx, hz⟩), zero_mul])]
        refine Finset.sum_congr rfl fun z _ => by simp [U, hx, hy, z.2]
      rw [hsum]
      have h := congr_fun (congr_fun hV2 ⟨x, hx⟩) ⟨y, hy⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Subtype.mk.injEq] at h
      exact h
    · have hy' : y ∈ W := by by_contra h; exact hy h
      have hne : x ≠ y := fun h => hx (h ▸ hy')
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : z ∈ W
      · rw [hU_cross x z (Or.inr ⟨hx, hz⟩), zero_mul]
      · rw [hU_cross y z (Or.inl ⟨hy', hz⟩), star_zero, mul_zero]
    · have hx' : x ∈ W := by by_contra h; exact hx h
      have hne : x ≠ y := fun h => hy (h ▸ hx')
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : z ∈ W
      · rw [hU_cross y z (Or.inr ⟨hy, hz⟩), star_zero, mul_zero]
      · rw [hU_cross x z (Or.inl ⟨hx', hz⟩), zero_mul]
    · have hx' : x ∈ W := by by_contra h; exact hx h
      have hy' : y ∈ W := by by_contra h; exact hy h
      have hterm : ∀ z : Torus d L, U x z * star (U y z) =
          if x = z then if y = z then 1 else 0 else 0 := by
        intro z
        by_cases hxz : x = z
        · subst hxz
          by_cases hyx : y = x <;> simp [U, hx', hy', hyx]
        · simp [U, hx', hxz]
      rw [Finset.sum_congr rfl fun z _ => hterm z]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hyx : y ≠ x := Ne.symm hxy
        simp [hxy, hyx]
  have hdiag : extendByZero W A = U * Matrix.diagonal (fun z => (ev z : ℂ)) * Uᴴ := by
    ext x y
    have hrhs : (U * Matrix.diagonal (fun z => (ev z : ℂ)) * Uᴴ) x y =
        ∑ z : Torus d L, U x z * (ev z : ℂ) * star (U y z) := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hrhs]
    by_cases hx : x ∉ W <;> by_cases hy : y ∉ W
    · simp only [extendByZero, hx, hy, ↓reduceDIte]
      have hsum : ∑ z : Torus d L, U x z * (ev z : ℂ) * star (U y z) =
          ∑ z : {z : Torus d L // z ∉ W}, V ⟨x, hx⟩ z * (hA.eigenvalues z : ℂ) * star (V ⟨y, hy⟩ z) := by
        rw [sum_compl_eq_subtype W (fun z => U x z * (ev z : ℂ) * star (U y z))
          (fun z hz => by simp [ev, hz])]
        refine Finset.sum_congr rfl fun z _ => by simp [U, ev, hx, hy, z.2]
      rw [hsum]
      have h := congr_fun (congr_fun hspec ⟨x, hx⟩) ⟨y, hy⟩
      simpa [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h
    · have hy' : y ∈ W := by by_contra h; exact hy h
      simp only [extendByZero, hx, hy, ↓reduceDIte]
      symm; refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : z ∈ W
      · simp [ev, hz]
      · rw [hU_cross y z (Or.inl ⟨hy', hz⟩), star_zero, mul_zero]
    · have hx' : x ∈ W := by by_contra h; exact hx h
      simp only [extendByZero, hx, ↓reduceDIte]
      symm; refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : z ∈ W
      · simp [ev, hz]
      · rw [hU_cross x z (Or.inl ⟨hx', hz⟩), zero_mul, zero_mul]
    · have hx' : x ∈ W := by by_contra h; exact hx h
      simp only [extendByZero, hx, ↓reduceDIte]
      symm; refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : z ∈ W
      · simp [ev, hz]
      · rw [hU_cross x z (Or.inl ⟨hx', hz⟩), zero_mul, zero_mul]
  have hExtHerm : (extendByZero W A).IsHermitian := by
    ext x y
    simp only [Matrix.conjTranspose_apply, extendByZero]
    by_cases hx : x ∉ W <;> by_cases hy : y ∉ W
    · simp only [hx, hy, ↓reduceDIte]
      have h := congr_fun (congr_fun hA ⟨x, hx⟩) ⟨y, hy⟩
      simpa [Matrix.conjTranspose_apply] using h
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
  unfold trBinEnt opBinEnt
  rw [cfc_eq_unitary_diagonal hExtHerm ev hU1 hU2 hdiag binEnt,
    cfc_eq_unitary_diagonal hA hA.eigenvalues hV1 hV2 hspec binEnt,
    trace_unitary_diagonal_re U hU1, trace_unitary_diagonal_re V hV1]
  rw [sum_compl_eq_subtype W (fun z => binEnt (ev z)) (fun z hz => by simp [ev, hz, binEnt_zero])]
  refine Finset.sum_congr rfl fun a _ => by simp [ev, a.2]

private lemma single_W_fermi_variational {d L : ℕ} [NeZero L]
    (U : Repulsion) (T : ℝ) (hT : 0 < T) (μ : ℝ) (W : Finset (Torus d L))
    (Γ : Matrix (Torus d L) (Torus d L) ℂ) (hΓ : AdmissibleDM U W Γ) :
    -T * fermionLogZ d L U T μ W ≤ elecEnergy U μ W Γ - T * trBinEnt Γ := by
  cases U with
  | finite u =>
    have hH := hopping_plus_proj_isHermitian d L u W
    have hv := matrix_fermi_variational hH hΓ.1 hT μ
    have hen : ((hoppingMatrix d L + (u : ℂ) • projMatrix W -
        (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) * Γ).trace.re =
        elecEnergy (.finite u) μ W Γ := by
      unfold elecEnergy
      have hsplit : hoppingMatrix d L + (u : ℂ) • projMatrix W -
          (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ) =
          (hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) +
          (u : ℂ) • projMatrix W := by abel
      rw [hsplit, Matrix.add_mul, Matrix.trace_add, Complex.add_re, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      congr 2
      simp only [Matrix.trace, Matrix.diag_apply, projMatrix, Matrix.diagonal_mul, Complex.re_sum]
      rw [← Finset.sum_subset (Finset.subset_univ W)]
      · refine Finset.sum_congr rfl fun x hx => by simp [hx]
      · intro x _ hx; simp [hx]
    rw [fermionLogZ, ← hen]
    exact hv
  | infinite =>
    let ΓΩ : Matrix {x : Torus d L // x ∉ W} {x : Torus d L // x ∉ W} ℂ := fun a b => Γ a.1 b.1
    have hzero_row : ∀ x ∈ W, ∀ y, Γ x y = 0 := hΓ.2 rfl
    have hzero_col : ∀ x, ∀ y ∈ W, Γ x y = 0 := by
      intro x y hy
      have h := congr_fun (congr_fun hΓ.1.1.isHermitian x) y
      simp only [Matrix.conjTranspose_apply] at h
      rw [← h, hzero_row y hy x, star_zero]
    have hExt : Γ = extendByZero W ΓΩ := by
      ext x y
      by_cases hx : x ∉ W <;> by_cases hy : y ∉ W
      · simp [extendByZero, ΓΩ, hx, hy]
      · push Not at hy; simp [extendByZero, hx, hy, hzero_col x y hy]
      · push Not at hx; simp [extendByZero, hx, hzero_row x hx y]
      · push Not at hx; simp [extendByZero, hx, hzero_row x hx y]
    have hΓΩ_dm : IsOneParticleDM ΓΩ := by
      have lift_psd : ∀ M : Matrix (Torus d L) (Torus d L) ℂ, M.PosSemidef →
          (Matrix.of fun (a b : {x : Torus d L // x ∉ W}) => M a.1 b.1).PosSemidef := by
        intro M hM
        rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
        refine ⟨?_, fun v => ?_⟩
        · ext a b
          have h := congr_fun (congr_fun hM.1 a.1) b.1
          simpa [Matrix.conjTranspose_apply] using h
        · let v' : Torus d L → ℂ := fun x => if hx : x ∉ W then v ⟨x, hx⟩ else 0
          have hq := hM.2 v'
          have heq : star v' ⬝ᵥ M.mulVec v' =
              star v ⬝ᵥ (Matrix.of fun (a b : {x : Torus d L // x ∉ W}) => M a.1 b.1).mulVec v := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply]
            rw [sum_compl_eq_subtype W (fun x => star (v' x) * ∑ y, M x y * v' y)
              (fun x hx => by simp [v', hx])]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [v', a.2, ↓reduceDIte]
            congr 1
            rw [sum_compl_eq_subtype W (fun y => M a.1 y * v' y) (fun y hy => by simp [v', hy])]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp [v', b.2]
          rwa [← heq]
      constructor
      · exact lift_psd Γ hΓ.1.1
      · have h1 : (1 - ΓΩ) = Matrix.of fun (a b : {x : Torus d L // x ∉ W}) => (1 - Γ) a.1 b.1 := by
          ext a b
          change (1 : Matrix {x : Torus d L // x ∉ W} {x : Torus d L // x ∉ W} ℂ) a b - ΓΩ a b =
            (1 : Matrix (Torus d L) (Torus d L) ℂ) a.1 b.1 - Γ a.1 b.1
          by_cases h : a = b
          · subst h; simp [ΓΩ]
          · have h1 : a.1 ≠ b.1 := fun h' => h (Subtype.ext h')
            simp [ΓΩ, h, h1]
        rw [h1]
        exact lift_psd (1 - Γ) hΓ.1.2
    have hH := restrictedHopping_isHermitian d L W
    have hv := matrix_fermi_variational hH hΓΩ_dm hT μ
    have hent : trBinEnt Γ = trBinEnt ΓΩ := by
      rw [hExt]
      exact trBinEnt_extendByZero W hΓΩ_dm.1.isHermitian
    have hen : elecEnergy .infinite μ W Γ =
        ((restrictedHopping d L W - (μ : ℂ) • (1 : Matrix _ _ ℂ)) * ΓΩ).trace.re := by
      unfold elecEnergy
      rw [add_zero]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Complex.re_sum, restrictedHopping]
      rw [sum_compl_eq_subtype W
        (fun x => ∑ y, ((hoppingMatrix d L x y - (μ : ℂ) * if x = y then 1 else 0) * Γ y x).re)
        (fun x hx => Finset.sum_eq_zero fun y _ => by simp [hzero_col y x hx])]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [sum_compl_eq_subtype W
        (fun y => ((hoppingMatrix d L a.1 y - (μ : ℂ) * if a.1 = y then 1 else 0) * Γ y a.1).re)
        (fun y hy => by simp [hzero_row y hy a.1])]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [ΓΩ, Subtype.ext_iff]
    rw [fermionLogZ, hent, hen]
    exact hv

private lemma kl_finset_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    (p E : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {T : ℝ} (hT : 0 < T) :
    -T * Real.log (∑ i : ι, Real.exp (-E i / T)) ≤
      ∑ i : ι, p i * E i - T * shannonEnt p := by
  let Z : ℝ := ∑ i : ι, Real.exp (-E i / T)
  have hZpos : 0 < Z :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  let q : ι → ℝ := fun i => Real.exp (-E i / T) / Z
  have hqpos : ∀ i, 0 < q i := fun i => div_pos (Real.exp_pos _) hZpos
  have hqsum : ∑ i : ι, q i = 1 := by
    dsimp [q]; rw [← Finset.sum_div, div_self (ne_of_gt hZpos)]
  have hterm : ∀ i : ι, p i - q i ≤ p i * Real.log (p i) - p i * Real.log (q i) := by
    intro i
    by_cases hpi : p i = 0
    · simp [hpi, le_of_lt (hqpos i)]
    · have hpi_pos : 0 < p i := lt_of_le_of_ne (hp0 i) (Ne.symm hpi)
      have hl := Real.log_le_sub_one_of_pos (div_pos (hqpos i) hpi_pos)
      rw [Real.log_div (ne_of_gt (hqpos i)) (ne_of_gt hpi_pos)] at hl
      have hm := mul_le_mul_of_nonneg_left hl (le_of_lt hpi_pos)
      have hr : p i * (q i / p i - 1) = q i - p i := by field_simp [ne_of_gt hpi_pos]
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
  rw [Finset.sum_sub_distrib, hp1, hqsum, sub_self, Finset.sum_sub_distrib] at hsum
  have hlogq : ∀ i, Real.log (q i) = -E i / T - Real.log Z := by
    intro i
    dsimp [q]
    rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZpos), Real.log_exp]
  have hmul := mul_le_mul_of_nonneg_left hsum (le_of_lt hT)
  rw [mul_zero] at hmul
  have hid : T * ((∑ i : ι, p i * Real.log (p i)) - ∑ i : ι, p i * Real.log (q i)) =
      (∑ i : ι, p i * E i) - T * shannonEnt p - (-T * Real.log Z) := by
    simp_rw [hlogq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
    unfold shannonEnt
    have hE : T * (∑ i : ι, p i * (-E i / T)) = -∑ i : ι, p i * E i := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp [ne_of_gt hT]
    linarith
  linarith

/-- **Free-fermion variational principle (eq. (2.1) + Gibbs principle)**:
    every finite-volume state `f` satisfies `F^{μ_h}(f) ≥ -P_L N`, and there exists a
    translation-invariant Gibbs equilibrium state achieving equality. -/
theorem freeEnergyFunc_ge_neg_finitePressure {d L : ℕ} [NeZero L] (_hL : 3 ≤ L)
    (U : Repulsion) (T : ℝ) (hT : 0 < T) (μ μh : ℝ) (f : State d L U) :
    -finitePressure d L U T μ μh * ((L ^ d : ℕ) : ℝ) ≤ freeEnergyFunc d L U T μ μh f := by
  have hLd_pos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos L) d)
  let E : Finset (Torus d L) → ℝ := fun W =>
    -T * fermionLogZ d L U T μ W - μh * (W.card : ℝ)
  have h1 : ∑ W : Finset (Torus d L), f.heavyLaw W * E W ≤
      ∑ W : Finset (Torus d L), f.heavyLaw W *
        (elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) - μh * (W.card : ℝ)) := by
    refine Finset.sum_le_sum fun W _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (f.heavyLaw_nonneg W)
    have hv := single_W_fermi_variational U T hT μ W (f.dm W) (f.dm_admissible W)
    dsimp [E]; linarith
  have h2 := kl_finset_nonneg f.heavyLaw E f.heavyLaw_nonneg f.heavyLaw_sum hT
  have hP : -finitePressure d L U T μ μh * ((L ^ d : ℕ) : ℝ) =
      -T * Real.log (∑ W : Finset (Torus d L), Real.exp (-E W / T)) := by
    unfold finitePressure
    have hEexp : ∀ W : Finset (Torus d L),
        -E W / T = μh * (W.card : ℝ) / T + fermionLogZ d L U T μ W := by
      intro W; dsimp [E]; field_simp [ne_of_gt hT]; ring
    simp_rw [hEexp]
    field_simp [ne_of_gt hLd_pos]
  unfold freeEnergyFunc
  linarith

private lemma fermionLogZ_translate {d L : ℕ} [NeZero L] (U : Repulsion) (T μ : ℝ)
    (t : Torus d L) (W : Finset (Torus d L)) :
    fermionLogZ d L U T μ (W.image (· + t)) = fermionLogZ d L U T μ W := by
  have hadj_trans : ∀ x y : Torus d L, torusAdj (x + t) (y + t) ↔ torusAdj x y := by
    intro x y
    unfold torusAdj
    constructor <;> rintro ⟨j, hne, hdir⟩ <;> refine ⟨j, fun i hi => ?_, ?_⟩
    · have := hne i hi; simp only [Pi.add_apply] at this; exact add_right_cancel this
    · rcases hdir with h | h <;> simp only [Pi.add_apply] at h
      · left; exact add_right_cancel (b := t j) (by linear_combination h)
      · right; exact add_right_cancel (b := t j) (by linear_combination h)
    · simp [Pi.add_apply, hne i hi]
    · rcases hdir with h | h
      · left; simp only [Pi.add_apply]; linear_combination h
      · right; simp only [Pi.add_apply]; linear_combination h
  have hmem_trans : ∀ x : Torus d L, x + t ∈ W.image (· + t) ↔ x ∈ W := by
    intro x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have : y = x := add_right_cancel hyx
      rwa [← this]
    · intro hx; exact ⟨x, hx, rfl⟩
  cases U with
  | finite u =>
    let H1 := hoppingMatrix d L + (u : ℂ) • projMatrix W
    let H2 := hoppingMatrix d L + (u : ℂ) • projMatrix (W.image (· + t))
    have hH1 : H1.IsHermitian := hopping_plus_proj_isHermitian d L u W
    have hH2 : H2.IsHermitian := hopping_plus_proj_isHermitian d L u (W.image (· + t))
    let P : Matrix (Torus d L) (Torus d L) ℂ := Matrix.of fun x y => if x = y + t then 1 else 0
    have hP1 : Pᴴ * P = 1 := by
      ext x y
      change (∑ z : Torus d L, star (P z x) * P z y) = if x = y then 1 else 0
      have hterm : ∀ z : Torus d L, star (P z x) * P z y =
          if z = x + t then if x = y then 1 else 0 else 0 := by
        intro z
        by_cases hz : z = x + t
        · subst hz
          by_cases hxy : x = y
          · subst hxy; simp [P]
          · have hne : x + t ≠ y + t := fun h' => hxy (add_right_cancel h')
            simp [P, hxy, hne]
        · simp [P, hz]
      rw [Finset.sum_congr rfl fun z _ => hterm z]
      simp [Finset.sum_ite_eq']
    have hP2 : P * Pᴴ = 1 := by
      ext x y
      change (∑ z : Torus d L, P x z * star (P y z)) = if x = y then 1 else 0
      have hterm : ∀ z : Torus d L, P x z * star (P y z) =
          if z = x - t then if x = y then 1 else 0 else 0 := by
        intro z
        by_cases hz : z = x - t
        · subst hz
          by_cases hxy : x = y
          · subst hxy; simp [P]
          · have hyx : y ≠ x := Ne.symm hxy
            simp [P, hxy, hyx]
        · have hne : x ≠ z + t := fun h => hz (eq_sub_of_add_eq h.symm)
          simp [P, hz, hne]
      rw [Finset.sum_congr rfl fun z _ => hterm z]
      simp [Finset.sum_ite_eq']
    have hconj : H2 = P * H1 * Pᴴ := by
      ext x y
      change H2 x y = ∑ z : Torus d L, (∑ k : Torus d L, P x k * H1 k z) * star (P y z)
      have hinner : ∀ z : Torus d L, (∑ k : Torus d L, P x k * H1 k z) = H1 (x - t) z := by
        intro z
        have ht : ∀ k : Torus d L, P x k * H1 k z = if k = x - t then H1 k z else 0 := by
          intro k
          by_cases hk : k = x - t
          · subst hk; simp [P]
          · have hne : x ≠ k + t := fun h => hk (eq_sub_of_add_eq h.symm)
            simp [P, hk, hne]
        rw [Finset.sum_congr rfl fun k _ => ht k]
        simp [Finset.sum_ite_eq']
      rw [Finset.sum_congr rfl fun z _ => by rw [hinner z]]
      have houter : ∀ z : Torus d L, H1 (x - t) z * star (P y z) =
          if z = y - t then H1 (x - t) z else 0 := by
        intro z
        by_cases hz : z = y - t
        · subst hz; simp [P]
        · have hne : y ≠ z + t := fun h => hz (eq_sub_of_add_eq h.symm)
          simp [P, hz, hne]
      rw [Finset.sum_congr rfl fun z _ => houter z]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp [H1, H2, hoppingMatrix, projMatrix]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      have hadj : torusAdj x y ↔ torusAdj (x - t) (y - t) := by
        simpa [sub_add_cancel] using hadj_trans (x - t) (y - t)
      have heq : (x = y) ↔ (x - t = y - t) := by
        constructor
        · intro h; rw [h]
        · intro h; simpa using congr_arg (· + t) h
      have hmem : x ∈ W.image (· + t) ↔ x - t ∈ W := by
        simpa [sub_add_cancel] using hmem_trans (x - t)
      by_cases h2 : x - t = y - t
      · have hxy : x = y := heq.mpr h2
        subst hxy
        simp [hadj, hmem, sub_eq_add_neg]
      · have hne : x ≠ y := fun h => h2 (heq.mp h)
        simp [hadj, h2, hne]
    set V : Matrix (Torus d L) (Torus d L) ℂ := (hH1.eigenvectorUnitary : Matrix (Torus d L) (Torus d L) ℂ)
    have hV1 : Vᴴ * V = 1 := by
      simpa [V, Matrix.star_eq_conjTranspose] using hH1.eigenvectorUnitary.2.1
    have hV2 : V * Vᴴ = 1 := by
      simpa [V, Matrix.star_eq_conjTranspose] using hH1.eigenvectorUnitary.2.2
    have hspec : H1 = V * Matrix.diagonal (fun i => (hH1.eigenvalues i : ℂ)) * Vᴴ := by
      simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hH1.spectral_theorem
    set Q : Matrix (Torus d L) (Torus d L) ℂ := P * V
    have hQ1 : Qᴴ * Q = 1 := by
      calc Qᴴ * Q = Vᴴ * (Pᴴ * P) * V := by simp [Q, Matrix.mul_assoc]
        _ = 1 := by rw [hP1, Matrix.mul_one, hV1]
    have hQ2 : Q * Qᴴ = 1 := by
      calc Q * Qᴴ = P * (V * Vᴴ) * Pᴴ := by simp [Q, Matrix.mul_assoc]
        _ = 1 := by rw [hV2, Matrix.mul_one, hP2]
    have hspec2 : H2 = Q * Matrix.diagonal (fun i => (hH1.eigenvalues i : ℂ)) * Qᴴ := by
      calc H2 = P * H1 * Pᴴ := hconj
        _ = P * (V * Matrix.diagonal (fun i => (hH1.eigenvalues i : ℂ)) * Vᴴ) * Pᴴ := by
          conv_lhs => rw [hspec]
        _ = Q * Matrix.diagonal (fun i => (hH1.eigenvalues i : ℂ)) * Qᴴ := by
          simp [Q, Matrix.mul_assoc]
    unfold fermionLogZ
    dsimp only
    rw [cfc_eq_unitary_diagonal hH2 hH1.eigenvalues hQ1 hQ2 hspec2,
      cfc_eq_unitary_diagonal hH1 hH1.eigenvalues hV1 hV2 hspec,
      trace_unitary_diagonal_re Q hQ1, trace_unitary_diagonal_re V hV1]
  | infinite =>
    let e : {x : Torus d L // x ∉ W} ≃ {x : Torus d L // x ∉ W.image (· + t)} :=
      { toFun := fun a => ⟨a.1 + t, fun h => a.2 ((hmem_trans a.1).mp h)⟩
        invFun := fun b => ⟨b.1 - t, fun h => b.2 (by simpa [sub_add_cancel] using (hmem_trans (b.1 - t)).mpr h)⟩
        left_inv := fun a => by ext; simp
        right_inv := fun b => by ext; simp }
    let H1 := restrictedHopping d L W
    let H2 := restrictedHopping d L (W.image (· + t))
    have hH1 : H1.IsHermitian := restrictedHopping_isHermitian d L W
    have hH2 : H2.IsHermitian := restrictedHopping_isHermitian d L (W.image (· + t))
    have hH2_eq : ∀ a b, H2 a b = H1 (e.symm a) (e.symm b) := by
      intro a b
      dsimp [H1, H2, restrictedHopping, hoppingMatrix, e]
      have hadj : torusAdj a.1 b.1 ↔ torusAdj (a.1 - t) (b.1 - t) := by
        simpa [sub_add_cancel] using hadj_trans (a.1 - t) (b.1 - t)
      by_cases h : torusAdj (a.1 - t) (b.1 - t) <;> simp [hadj, h]
    set V : Matrix {x : Torus d L // x ∉ W} {x : Torus d L // x ∉ W} ℂ :=
      (hH1.eigenvectorUnitary : Matrix {x : Torus d L // x ∉ W} {x : Torus d L // x ∉ W} ℂ)
    have hV1 : Vᴴ * V = 1 := by
      simpa [V, Matrix.star_eq_conjTranspose] using hH1.eigenvectorUnitary.2.1
    have hV2 : V * Vᴴ = 1 := by
      simpa [V, Matrix.star_eq_conjTranspose] using hH1.eigenvectorUnitary.2.2
    have hspec : H1 = V * Matrix.diagonal (fun i => (hH1.eigenvalues i : ℂ)) * Vᴴ := by
      simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hH1.spectral_theorem
    let Q : Matrix {x : Torus d L // x ∉ W.image (· + t)} {x : Torus d L // x ∉ W.image (· + t)} ℂ :=
      Matrix.of fun a b => V (e.symm a) (e.symm b)
    have hQ1 : Qᴴ * Q = 1 := by
      ext a b
      change (∑ z, star (V (e.symm z) (e.symm a)) * V (e.symm z) (e.symm b)) =
        if a = b then 1 else 0
      rw [Fintype.sum_equiv e.symm _ (fun z => star (V z (e.symm a)) * V z (e.symm b)) (fun _ => rfl)]
      have h := congr_fun (congr_fun hV1 (e.symm a)) (e.symm b)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        EmbeddingLike.apply_eq_iff_eq] at h
      exact h
    have hQ2 : Q * Qᴴ = 1 := by
      ext a b
      change (∑ z, V (e.symm a) (e.symm z) * star (V (e.symm b) (e.symm z))) =
        if a = b then 1 else 0
      rw [Fintype.sum_equiv e.symm _ (fun z => V (e.symm a) z * star (V (e.symm b) z)) (fun _ => rfl)]
      have h := congr_fun (congr_fun hV2 (e.symm a)) (e.symm b)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        EmbeddingLike.apply_eq_iff_eq] at h
      exact h
    have hspec2 : H2 = Q * Matrix.diagonal (fun b => (hH1.eigenvalues (e.symm b) : ℂ)) * Qᴴ := by
      ext a b
      rw [hH2_eq a b]
      have h := congr_fun (congr_fun hspec (e.symm a)) (e.symm b)
      rw [h]
      have hrhs : (Q * Matrix.diagonal (fun c => (hH1.eigenvalues (e.symm c) : ℂ)) * Qᴴ) a b =
          ∑ c, V (e.symm a) (e.symm c) * (hH1.eigenvalues (e.symm c) : ℂ) * star (V (e.symm b) (e.symm c)) := by
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Q, Matrix.of_apply]
      have hlhs : (V * Matrix.diagonal (fun i => (hH1.eigenvalues i : ℂ)) * Vᴴ) (e.symm a) (e.symm b) =
          ∑ i, V (e.symm a) i * (hH1.eigenvalues i : ℂ) * star (V (e.symm b) i) := by
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hlhs, hrhs]
      exact (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).symm
    unfold fermionLogZ
    dsimp only
    rw [cfc_eq_unitary_diagonal hH2 (fun b => hH1.eigenvalues (e.symm b)) hQ1 hQ2 hspec2,
      cfc_eq_unitary_diagonal hH1 hH1.eigenvalues hV1 hV2 hspec,
      trace_unitary_diagonal_re Q hQ1, trace_unitary_diagonal_re V hV1]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

theorem exists_finitePressure_minimizer {d L : ℕ} [NeZero L] (_hL : 3 ≤ L)
    (U : Repulsion) (T : ℝ) (hT : 0 < T) (μ μh : ℝ) :
    ∃ f : State d L U,
      freeEnergyFunc d L U T μ μh f = -finitePressure d L U T μ μh * ((L ^ d : ℕ) : ℝ) ∧
      (∀ (t : Torus d L) (W : Finset (Torus d L)), f.heavyLaw (W.image (· + t)) = f.heavyLaw W) := by
  have hLd_pos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos L) d)
  let weight : Finset (Torus d L) → ℝ := fun W =>
    Real.exp (μh * (W.card : ℝ) / T + fermionLogZ d L U T μ W)
  let Z : ℝ := ∑ W : Finset (Torus d L), weight W
  have hZpos : 0 < Z :=
    Finset.sum_pos (fun W _ => Real.exp_pos _) Finset.univ_nonempty
  let P : Finset (Torus d L) → ℝ := fun W => weight W / Z
  have hP0 : ∀ W, 0 ≤ P W := fun W => div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZpos)
  have hP1 : ∑ W : Finset (Torus d L), P W = 1 := by
    dsimp [P]; rw [← Finset.sum_div, div_self (ne_of_gt hZpos)]
  let dmStar : Finset (Torus d L) → Matrix (Torus d L) (Torus d L) ℂ := fun W =>
    match U with
    | .finite u =>
        cfc (fun e : ℝ => (1 + Real.exp ((e - μ) / T))⁻¹)
          (hoppingMatrix d L + (u : ℂ) • projMatrix W)
    | .infinite =>
        extendByZero W (cfc (fun e : ℝ => (1 + Real.exp ((e - μ) / T))⁻¹)
          (restrictedHopping d L W))
  have hdm_adm : ∀ W, AdmissibleDM U W (dmStar W) := by
    intro W
    cases U with
    | finite u =>
      have hm := matrix_fermi_minimizer (hopping_plus_proj_isHermitian d L u W) hT μ
      exact ⟨hm.1, fun h => by cases h⟩
    | infinite =>
      have hH := restrictedHopping_isHermitian d L W
      have hm := matrix_fermi_minimizer hH hT μ
      set GΩ := cfc (fun e : ℝ => (1 + Real.exp ((e - μ) / T))⁻¹) (restrictedHopping d L W)
      have hGeq_fn : ∀ v : Torus d L → ℂ,
          star v ⬝ᵥ (extendByZero W GΩ).mulVec v =
            star (fun a : {x : Torus d L // x ∉ W} => v a.1) ⬝ᵥ
              GΩ.mulVec (fun a : {x : Torus d L // x ∉ W} => v a.1) := by
        intro v
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, extendByZero]
        rw [sum_compl_eq_subtype W
          (fun x => star (v x) * ∑ y, (if hx : x ∉ W then if hy : y ∉ W then GΩ ⟨x, hx⟩ ⟨y, hy⟩ else 0 else 0) * v y)
          (fun x hx => by
            have h0 : ∑ y : Torus d L,
                (if hx0 : x ∉ W then if hy0 : y ∉ W then GΩ ⟨x, hx0⟩ ⟨y, hy0⟩ else 0 else 0) * v y = 0 :=
              Finset.sum_eq_zero fun y _ => by simp [hx]
            rw [h0, mul_zero])]
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        rw [sum_compl_eq_subtype W
          (fun y => (if hx : a.1 ∉ W then if hy : y ∉ W then GΩ ⟨a.1, hx⟩ ⟨y, hy⟩ else 0 else 0) * v y)
          (fun y hy => by simp [a.2, hy])]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp [a.2, b.2]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun v => ?_⟩
        · ext x y
          simp only [dmStar, extendByZero, Matrix.conjTranspose_apply]
          by_cases hx : x ∉ W <;> by_cases hy : y ∉ W
          · simp only [hx, hy, ↓reduceDIte]
            have h := congr_fun (congr_fun hm.1.1.isHermitian ⟨x, hx⟩) ⟨y, hy⟩
            simpa [Matrix.conjTranspose_apply] using h
          · simp [hx, hy]
          · simp [hx, hy]
          · simp [hx, hy]
        · have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hm.1.1).2 (fun a => v a.1)
          change 0 ≤ star v ⬝ᵥ (extendByZero W GΩ).mulVec v
          rw [hGeq_fn v]
          exact hq
      · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun v => ?_⟩
        · ext x y
          simp only [dmStar, Matrix.sub_apply, Matrix.one_apply, extendByZero,
            Matrix.conjTranspose_apply, star_sub]
          by_cases hx : x ∉ W <;> by_cases hy : y ∉ W
          · simp only [hx, hy, ↓reduceDIte]
            have h := congr_fun (congr_fun hm.1.1.isHermitian ⟨x, hx⟩) ⟨y, hy⟩
            by_cases hxy : x = y
            · subst hxy; simpa [Matrix.conjTranspose_apply] using h
            · have hyx : y ≠ x := Ne.symm hxy
              simpa [Matrix.conjTranspose_apply, hxy, hyx] using h
          · have hne : x ≠ y := fun h => hy (h ▸ hx)
            have hne' : y ≠ x := Ne.symm hne
            simp [hx, hy, hne, hne']
          · have hne : x ≠ y := fun h => hx (h.symm ▸ hy)
            have hne' : y ≠ x := Ne.symm hne
            simp [hx, hy, hne, hne']
          · by_cases hxy : x = y
            · subst hxy; simp [hx]
            · have hyx : y ≠ x := Ne.symm hxy
              simp [hx, hy, hxy, hyx]
        · let vΩ : {x : Torus d L // x ∉ W} → ℂ := fun a => v a.1
          have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hm.1.2).2 vΩ
          have hdecomp : star v ⬝ᵥ (1 - extendByZero W GΩ).mulVec v =
              star vΩ ⬝ᵥ (1 - GΩ).mulVec vΩ + ∑ x ∈ W, star (v x) * v x := by
            have h1 : star v ⬝ᵥ (1 - extendByZero W GΩ).mulVec v =
                (∑ x : Torus d L, star (v x) * v x) - star v ⬝ᵥ (extendByZero W GΩ).mulVec v := by
              rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
              rfl
            have h2 : star vΩ ⬝ᵥ (1 - GΩ).mulVec vΩ =
                (∑ x : {x : Torus d L // x ∉ W}, star (vΩ x) * vΩ x) - star vΩ ⬝ᵥ GΩ.mulVec vΩ := by
              rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
              rfl
            have hsum_split : (∑ x : Torus d L, star (v x) * v x) =
                (∑ x : {x : Torus d L // x ∉ W}, star (vΩ x) * vΩ x) + ∑ x ∈ W, star (v x) * v x := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Torus d L => x ∉ W)]
              congr 1
              · exact Finset.sum_subtype (Finset.univ.filter (fun z : Torus d L => z ∉ W))
                  (fun z => by simp) (fun z => star (v z) * v z)
              · have hW : Finset.univ.filter (fun x : Torus d L => ¬ x ∉ W) = W := by
                  ext x; simp
                rw [hW]
            rw [h1, h2, hsum_split, hGeq_fn v]
            ring
          have hW_nonneg : 0 ≤ ∑ x ∈ W, star (v x) * v x :=
            Finset.sum_nonneg fun x _ => star_mul_self_nonneg (v x)
          change 0 ≤ star v ⬝ᵥ (1 - extendByZero W GΩ).mulVec v
          rw [hdecomp]
          exact add_nonneg hq hW_nonneg
      · intro _ x hx y
        simp [dmStar, extendByZero, hx]
  have hsingle_eq : ∀ W,
      elecEnergy U μ W (dmStar W) - T * trBinEnt (dmStar W) =
        -T * fermionLogZ d L U T μ W := by
    intro W
    cases U with
    | finite u =>
      have hm := matrix_fermi_minimizer (hopping_plus_proj_isHermitian d L u W) hT μ
      have hen : ((hoppingMatrix d L + (u : ℂ) • projMatrix W -
          (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) * dmStar W).trace.re =
          elecEnergy (.finite u) μ W (dmStar W) := by
        unfold elecEnergy
        have hsplit : hoppingMatrix d L + (u : ℂ) • projMatrix W -
            (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ) =
            (hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) +
            (u : ℂ) • projMatrix W := by abel
        rw [hsplit, Matrix.add_mul, Matrix.trace_add, Complex.add_re, Matrix.smul_mul,
          Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        congr 2
        simp only [Matrix.trace, Matrix.diag_apply, projMatrix, Matrix.diagonal_mul, Complex.re_sum]
        rw [← Finset.sum_subset (Finset.subset_univ W)]
        · refine Finset.sum_congr rfl fun x hx => by simp [hx]
        · intro x _ hx; simp [hx]
      rw [fermionLogZ, ← hen]
      exact hm.2
    | infinite =>
      have hH := restrictedHopping_isHermitian d L W
      have hm := matrix_fermi_minimizer hH hT μ
      set GΩ := cfc (fun e : ℝ => (1 + Real.exp ((e - μ) / T))⁻¹) (restrictedHopping d L W)
      have hent : trBinEnt (dmStar W) = trBinEnt GΩ :=
        trBinEnt_extendByZero W hm.1.1.isHermitian
      have hen : elecEnergy .infinite μ W (dmStar W) =
          ((restrictedHopping d L W - (μ : ℂ) • (1 : Matrix _ _ ℂ)) * GΩ).trace.re := by
        unfold elecEnergy
        rw [add_zero]
        simp only [dmStar, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Complex.re_sum, restrictedHopping]
        rw [sum_compl_eq_subtype W
          (fun x => ∑ y, ((hoppingMatrix d L x y - (μ : ℂ) * if x = y then 1 else 0) *
            extendByZero W GΩ y x).re)
          (fun x hx => Finset.sum_eq_zero fun y _ => by
            by_cases hy : y ∉ W <;> simp [extendByZero, hx, hy])]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sum_compl_eq_subtype W
          (fun y => ((hoppingMatrix d L a.1 y - (μ : ℂ) * if a.1 = y then 1 else 0) *
            extendByZero W GΩ y a.1).re)
          (fun y hy => by simp [extendByZero, hy])]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp [extendByZero, a.2, b.2, Subtype.ext_iff]
      rw [fermionLogZ, hent, hen]
      exact hm.2
  refine ⟨⟨P, hP0, hP1, dmStar, hdm_adm⟩, ?_, ?_⟩
  · unfold freeEnergyFunc shannonEnt finitePressure
    simp_rw [hsingle_eq]
    have hlogP : ∀ W : Finset (Torus d L),
        Real.log (P W) = μh * (W.card : ℝ) / T + fermionLogZ d L U T μ W - Real.log Z := by
      intro W
      dsimp [P, weight]
      rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZpos), Real.log_exp]
    simp_rw [hlogP]
    have hcomb :
        (∑ W : Finset (Torus d L), P W * (-T * fermionLogZ d L U T μ W - μh * (W.card : ℝ))) -
          T * -∑ W : Finset (Torus d L),
            P W * (μh * (W.card : ℝ) / T + fermionLogZ d L U T μ W - Real.log Z) =
        -T * Real.log Z := by
      rw [mul_neg, sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      have hpt : ∀ W : Finset (Torus d L),
          P W * (-T * fermionLogZ d L U T μ W - μh * (W.card : ℝ)) +
            T * (P W * (μh * (W.card : ℝ) / T + fermionLogZ d L U T μ W - Real.log Z)) =
          P W * (-T * Real.log Z) := by
        intro W; field_simp [ne_of_gt hT]; ring
      simp_rw [hpt, ← Finset.sum_mul, hP1, one_mul]
    rw [hcomb]
    dsimp [Z, weight]
    field_simp [ne_of_gt hLd_pos]
  · intro t W
    dsimp [P, weight]
    have hcard : (W.image (· + t)).card = W.card :=
      Finset.card_image_of_injective W (add_left_injective t)
    rw [hcard, fermionLogZ_translate]

/-- **Finite-volume pressure convexity**: `(μ, μ_h) ↦ P_L(T, μ, μ_h)` is convex on `ℝ × ℝ`,
    and every Gibbs minimizer `f` yields a subgradient `(ρ_e(f), g(f))` of `P_L`. -/
theorem finitePressure_convex {d L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (U : Repulsion) (T : ℝ) (hT : 0 < T) :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ => finitePressure d L U T p.1 p.2) := by
  have hLd_pos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos L) d)
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab => ?_⟩
  obtain ⟨f, hf_eq, _⟩ := exists_finitePressure_minimizer hL U T hT
    (a * p₁.1 + b * p₂.1) (a * p₁.2 + b * p₂.2)
  have h1 := freeEnergyFunc_ge_neg_finitePressure hL U T hT p₁.1 p₁.2 f
  have h2 := freeEnergyFunc_ge_neg_finitePressure hL U T hT p₂.1 p₂.2 f
  have haff : freeEnergyFunc d L U T (a * p₁.1 + b * p₂.1) (a * p₁.2 + b * p₂.2) f =
      a * freeEnergyFunc d L U T p₁.1 p₁.2 f + b * freeEnergyFunc d L U T p₂.1 p₂.2 f := by
    have hlin : ∀ W : Finset (Torus d L),
        elecEnergy U (a * p₁.1 + b * p₂.1) W (f.dm W) - T * trBinEnt (f.dm W) -
            (a * p₁.2 + b * p₂.2) * (W.card : ℝ) =
        a * (elecEnergy U p₁.1 W (f.dm W) - T * trBinEnt (f.dm W) - p₁.2 * (W.card : ℝ)) +
        b * (elecEnergy U p₂.1 W (f.dm W) - T * trBinEnt (f.dm W) - p₂.2 * (W.card : ℝ)) := by
      intro W
      have helec : ∀ μ : ℝ, elecEnergy U μ W (f.dm W) =
          (hoppingMatrix d L * f.dm W).trace.re - μ * (f.dm W).trace.re +
            (elecEnergy U 0 W (f.dm W) - (hoppingMatrix d L * f.dm W).trace.re) := by
        intro μ
        unfold elecEnergy
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
          Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
          Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      set uTerm : ℝ := elecEnergy U 0 W (f.dm W) - (hoppingMatrix d L * f.dm W).trace.re
      rw [helec, helec, helec]
      calc (hoppingMatrix d L * f.dm W).trace.re - (a * p₁.1 + b * p₂.1) * (f.dm W).trace.re +
              uTerm - T * trBinEnt (f.dm W) - (a * p₁.2 + b * p₂.2) * (W.card : ℝ)
          = (a + b) * ((hoppingMatrix d L * f.dm W).trace.re + uTerm - T * trBinEnt (f.dm W)) -
              (a * p₁.1 + b * p₂.1) * (f.dm W).trace.re - (a * p₁.2 + b * p₂.2) * (W.card : ℝ) := by
            rw [hab, one_mul]; ring
        _ = _ := by ring
    unfold freeEnergyFunc
    simp_rw [hlin, mul_add, Finset.sum_add_distrib]
    have hs1 : ∑ W : Finset (Torus d L), f.heavyLaw W *
        (a * (elecEnergy U p₁.1 W (f.dm W) - T * trBinEnt (f.dm W) - p₁.2 * (W.card : ℝ))) =
        a * ∑ W : Finset (Torus d L), f.heavyLaw W *
          (elecEnergy U p₁.1 W (f.dm W) - T * trBinEnt (f.dm W) - p₁.2 * (W.card : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun W _ => by ring
    have hs2 : ∑ W : Finset (Torus d L), f.heavyLaw W *
        (b * (elecEnergy U p₂.1 W (f.dm W) - T * trBinEnt (f.dm W) - p₂.2 * (W.card : ℝ))) =
        b * ∑ W : Finset (Torus d L), f.heavyLaw W *
          (elecEnergy U p₂.1 W (f.dm W) - T * trBinEnt (f.dm W) - p₂.2 * (W.card : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun W _ => by ring
    rw [hs1, hs2]
    have hsh : T * shannonEnt f.heavyLaw = (a + b) * (T * shannonEnt f.heavyLaw) := by
      rw [hab, one_mul]
    linarith
  have hineq : -finitePressure d L U T (a * p₁.1 + b * p₂.1) (a * p₁.2 + b * p₂.2) * ((L ^ d : ℕ) : ℝ) ≥
      -(a * finitePressure d L U T p₁.1 p₁.2 + b * finitePressure d L U T p₂.1 p₂.2) * ((L ^ d : ℕ) : ℝ) := by
    have ha1 := mul_le_mul_of_nonneg_left h1 ha
    have hb2 := mul_le_mul_of_nonneg_left h2 hb
    linarith
  have hfinal : finitePressure d L U T (a * p₁.1 + b * p₂.1) (a * p₁.2 + b * p₂.2) * ((L ^ d : ℕ) : ℝ) ≤
      (a * finitePressure d L U T p₁.1 p₁.2 + b * finitePressure d L U T p₂.1 p₂.2) * ((L ^ d : ℕ) : ℝ) := by
    linarith
  simpa [Prod.smul_mk, smul_eq_mul] using le_of_mul_le_mul_right hfinal hLd_pos

/-- Discrete Fourier unitary matrix on `Torus d L`. -/
private noncomputable def fourierMatrix (d L : ℕ) [NeZero L] :
    Matrix (Torus d L) (Torus d L) ℂ :=
  fun x k =>
    (((L ^ d : ℕ) : ℝ).sqrt⁻¹ : ℂ) *
      Complex.exp (Complex.I * ∑ j : Fin d, ((torusMom L k j * ((x j).val : ℝ) : ℝ) : ℂ))

private lemma zmod_fourier_sum {L : ℕ} [NeZero L] (m : ZMod L) :
    ∑ a : ZMod L, Complex.exp (Complex.I * ((2 * Real.pi / (L : ℝ) * ((a.val : ℝ) * (m.val : ℝ)) : ℝ) : ℂ)) =
      if m = 0 then (L : ℂ) else 0 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
  let ζ : ℂ := Complex.exp (Complex.I * ((2 * Real.pi / (L : ℝ) * (m.val : ℝ) : ℝ) : ℂ))
  have hterm : ∀ a : ZMod L,
      Complex.exp (Complex.I * ((2 * Real.pi / (L : ℝ) * ((a.val : ℝ) * (m.val : ℝ)) : ℝ) : ℂ)) =
      ζ ^ a.val := by
    intro a
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  have hsum_range : ∑ a : ZMod L, ζ ^ a.val = ∑ n ∈ Finset.range L, ζ ^ n := by
    refine Finset.sum_nbij (fun a : ZMod L => a.val) ?_ ?_ ?_ ?_
    · intro a _; exact Finset.mem_range.mpr (ZMod.val_lt a)
    · intro a _ b _ hab; exact ZMod.val_injective L hab
    · intro n hn
      refine ⟨(n : ZMod L), Finset.mem_univ _, ?_⟩
      exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)
    · intro a _; rfl
  rw [hsum_range]
  by_cases hm : m = 0
  · subst hm
    simp [ζ]
  · simp only [hm, ↓reduceIte]
    have hm_pos : 0 < m.val := Nat.pos_of_ne_zero (fun h0 => hm ((ZMod.val_eq_zero m).mp h0))
    have hm_lt : m.val < L := ZMod.val_lt m
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hre : (2 * Real.pi / (L : ℝ)) * (m.val : ℝ) = (n : ℝ) * (2 * Real.pi) := by
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have hmul : ((2 * Real.pi / (L : ℝ) * (m.val : ℝ) : ℝ) : ℂ) = ((n : ℝ) * (2 * Real.pi) : ℝ) := by
          apply mul_left_cancel₀ hI
          simpa [mul_comm, mul_left_comm, mul_assoc] using hn
        exact Complex.ofReal_injective hmul
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have hm_eq : (m.val : ℝ) = (n : ℝ) * (L : ℝ) := by
        have h1 : (m.val : ℝ) / (L : ℝ) * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) := by
          calc (m.val : ℝ) / (L : ℝ) * (2 * Real.pi)
              = (2 * Real.pi / (L : ℝ)) * (m.val : ℝ) := by ring
            _ = (n : ℝ) * (2 * Real.pi) := hre
        have hdiv : (m.val : ℝ) / (L : ℝ) = (n : ℝ) := mul_right_cancel₀ (ne_of_gt h2pi) h1
        field_simp [hLne] at hdiv ⊢
        linarith
      have h0lt : (0 : ℝ) < (n : ℝ) := by
        have : (0 : ℝ) < (m.val : ℝ) := Nat.cast_pos.mpr hm_pos
        nlinarith
      have hlt1 : (n : ℝ) < 1 := by
        have : (m.val : ℝ) < (L : ℝ) := Nat.cast_lt.mpr hm_lt
        nlinarith
      have hn1 : (1 : ℤ) ≤ n := by
        have : (0 : ℤ) < n := by exact_mod_cast h0lt
        omega
      have hn0 : n < 1 := by exact_mod_cast hlt1
      omega
    have hζL : ζ ^ L = 1 := by
      rw [← Complex.exp_nat_mul]
      rw [Complex.exp_eq_one_iff]
      refine ⟨(m.val : ℤ), ?_⟩
      have hreal : (L : ℝ) * (2 * Real.pi / (L : ℝ) * (m.val : ℝ)) = (m.val : ℝ) * (2 * Real.pi) := by
        field_simp [hLne]
      calc (L : ℂ) * (Complex.I * ((2 * Real.pi / (L : ℝ) * (m.val : ℝ) : ℝ) : ℂ))
          = Complex.I * (((L : ℝ) * (2 * Real.pi / (L : ℝ) * (m.val : ℝ)) : ℝ) : ℂ) := by
            push_cast; ring
        _ = Complex.I * (((m.val : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by rw [hreal]
        _ = (m.val : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    have hgeom := geom_sum_mul ζ L
    have hzero : (∑ n ∈ Finset.range L, ζ ^ n) * (ζ - 1) = 0 := by
      rw [hgeom, hζL, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hζ_ne)

private lemma fourier_exp_mod {L : ℕ} [NeZero L] (a : ZMod L) (n : ℤ) :
    Complex.exp (Complex.I * ((2 * Real.pi / (L : ℝ) * ((a.val : ℝ) * (n : ℝ)) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi / (L : ℝ) * ((a.val : ℝ) * (((n : ZMod L).val : ℝ)) : ℝ) : ℝ) : ℂ)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
  rw [Complex.exp_eq_exp_iff_exists_int]
  have hdiv : ((L : ℤ)) ∣ (n - ((n : ZMod L).val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  rcases hdiv with ⟨q, hq⟩
  refine ⟨(a.val : ℤ) * q, ?_⟩
  have hqR : (n : ℝ) - ((n : ZMod L).val : ℝ) = (L : ℝ) * (q : ℝ) := by exact_mod_cast hq
  have hreal : (2 * Real.pi / (L : ℝ)) * ((a.val : ℝ) * (n : ℝ)) -
      (2 * Real.pi / (L : ℝ)) * ((a.val : ℝ) * ((n : ZMod L).val : ℝ)) =
      ((a.val : ℝ) * (q : ℝ)) * (2 * Real.pi) := by
    have : (a.val : ℝ) * (n : ℝ) - (a.val : ℝ) * ((n : ZMod L).val : ℝ) =
        (a.val : ℝ) * ((L : ℝ) * (q : ℝ)) := by nlinarith
    calc (2 * Real.pi / (L : ℝ)) * ((a.val : ℝ) * (n : ℝ)) -
          (2 * Real.pi / (L : ℝ)) * ((a.val : ℝ) * ((n : ZMod L).val : ℝ))
        = (2 * Real.pi / (L : ℝ)) * ((a.val : ℝ) * (n : ℝ) - (a.val : ℝ) * ((n : ZMod L).val : ℝ)) := by ring
      _ = (2 * Real.pi / (L : ℝ)) * ((a.val : ℝ) * ((L : ℝ) * (q : ℝ))) := by rw [this]
      _ = ((a.val : ℝ) * (q : ℝ)) * (2 * Real.pi) := by field_simp [hLne]
  have hdiff : Complex.I * ((2 * Real.pi / (L : ℝ) * ((a.val : ℝ) * (n : ℝ)) : ℝ) : ℂ) -
      Complex.I * ((2 * Real.pi / (L : ℝ) * ((a.val : ℝ) * ((n : ZMod L).val : ℝ)) : ℝ) : ℂ) =
      ((a.val : ℤ) * q : ℤ) * (2 * Real.pi * Complex.I) := by
    calc Complex.I * ((2 * Real.pi / (L : ℝ) * ((a.val : ℝ) * (n : ℝ)) : ℝ) : ℂ) -
          Complex.I * ((2 * Real.pi / (L : ℝ) * ((a.val : ℝ) * ((n : ZMod L).val : ℝ)) : ℝ) : ℂ)
        = Complex.I * (((2 * Real.pi / (L : ℝ)) * ((a.val : ℝ) * (n : ℝ)) -
            (2 * Real.pi / (L : ℝ)) * ((a.val : ℝ) * ((n : ZMod L).val : ℝ)) : ℝ) : ℂ) := by
          push_cast; ring
      _ = Complex.I * ((((a.val : ℝ) * (q : ℝ)) * (2 * Real.pi) : ℝ) : ℂ) := by rw [hreal]
      _ = ((a.val : ℤ) * q : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  linear_combination hdiff

private lemma fourierMatrix_conjTranspose_mul (d L : ℕ) [NeZero L] :
    (fourierMatrix d L)ᴴ * fourierMatrix d L = 1 := by
  have hLd_pos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos L) d)
  have hsqrt_sq : ((((L ^ d : ℕ) : ℝ).sqrt : ℂ)⁻¹) * ((((L ^ d : ℕ) : ℝ).sqrt : ℂ)⁻¹) =
      (((L ^ d : ℕ) : ℂ))⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hLd_pos),
      Complex.ofReal_natCast]
  ext k₁ k₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fourierMatrix, star_mul',
    Complex.star_def, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
    map_sum, neg_mul]
  have hfactor : ∀ x : Torus d L,
      (((((L ^ d : ℕ) : ℝ).sqrt : ℂ)⁻¹) *
        Complex.exp (-(Complex.I * ∑ j : Fin d, ((torusMom L k₁ j * ((x j).val : ℝ) : ℝ) : ℂ)))) *
      (((((L ^ d : ℕ) : ℝ).sqrt : ℂ)⁻¹) *
        Complex.exp (Complex.I * ∑ j : Fin d, ((torusMom L k₂ j * ((x j).val : ℝ) : ℝ) : ℂ))) =
      (((L ^ d : ℕ) : ℂ))⁻¹ *
        ∏ j : Fin d, Complex.exp (Complex.I *
          ((2 * Real.pi / (L : ℝ) * (((x j).val : ℝ) * (((k₂ j - k₁ j).val : ℝ))) : ℝ) : ℂ)) := by
    intro x
    calc _ = (((((L ^ d : ℕ) : ℝ).sqrt : ℂ)⁻¹) * ((((L ^ d : ℕ) : ℝ).sqrt : ℂ)⁻¹)) *
            (Complex.exp (-(Complex.I * ∑ j : Fin d, ((torusMom L k₁ j * ((x j).val : ℝ) : ℝ) : ℂ))) *
             Complex.exp (Complex.I * ∑ j : Fin d, ((torusMom L k₂ j * ((x j).val : ℝ) : ℝ) : ℂ))) := by ring
      _ = (((L ^ d : ℕ) : ℂ))⁻¹ *
            Complex.exp (∑ j : Fin d, Complex.I *
              ((2 * Real.pi / (L : ℝ) * (((x j).val : ℝ) * (((k₂ j).val : ℤ) - ((k₁ j).val : ℤ) : ℤ)) : ℝ) : ℂ)) := by
            rw [hsqrt_sq, ← Complex.exp_add]
            congr 2
            simp only [torusMom, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            push_cast
            ring
      _ = (((L ^ d : ℕ) : ℂ))⁻¹ *
            ∏ j : Fin d, Complex.exp (Complex.I *
              ((2 * Real.pi / (L : ℝ) * (((x j).val : ℝ) * (((k₂ j - k₁ j).val : ℝ))) : ℝ) : ℂ)) := by
            rw [Complex.exp_sum]
            congr 1
            refine Finset.prod_congr rfl fun j _ => ?_
            have := fourier_exp_mod (L := L) (x j) (((k₂ j).val : ℤ) - ((k₁ j).val : ℤ))
            simpa only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val] using this
  have hsum : ∑ x : Torus d L,
      (((((L ^ d : ℕ) : ℝ).sqrt : ℂ)⁻¹) *
        Complex.exp (-(Complex.I * ∑ j : Fin d, ((torusMom L k₁ j * ((x j).val : ℝ) : ℝ) : ℂ)))) *
      (((((L ^ d : ℕ) : ℝ).sqrt : ℂ)⁻¹) *
        Complex.exp (Complex.I * ∑ j : Fin d, ((torusMom L k₂ j * ((x j).val : ℝ) : ℝ) : ℂ))) =
      (((L ^ d : ℕ) : ℂ))⁻¹ *
        ∏ j : Fin d, ∑ a : ZMod L, Complex.exp (Complex.I *
          ((2 * Real.pi / (L : ℝ) * ((a.val : ℝ) * (((k₂ j - k₁ j).val : ℝ))) : ℝ) : ℂ)) := by
    calc _ = ∑ x : Torus d L, (((L ^ d : ℕ) : ℂ))⁻¹ *
              ∏ j : Fin d, Complex.exp (Complex.I *
                ((2 * Real.pi / (L : ℝ) * (((x j).val : ℝ) * (((k₂ j - k₁ j).val : ℝ))) : ℝ) : ℂ)) :=
            Finset.sum_congr rfl fun x _ => hfactor x
      _ = (((L ^ d : ℕ) : ℂ))⁻¹ *
            ∑ x : Torus d L, ∏ j : Fin d, Complex.exp (Complex.I *
              ((2 * Real.pi / (L : ℝ) * (((x j).val : ℝ) * (((k₂ j - k₁ j).val : ℝ))) : ℝ) : ℂ)) := by
            rw [← Finset.mul_sum]
      _ = _ := by
            congr 1
            exact (Fintype.prod_sum (fun (j : Fin d) (a : ZMod L) => Complex.exp (Complex.I *
              ((2 * Real.pi / (L : ℝ) * ((a.val : ℝ) * (((k₂ j - k₁ j).val : ℝ))) : ℝ) : ℂ)))).symm
  rw [hsum]
  simp_rw [zmod_fourier_sum]
  by_cases hEq : k₁ = k₂
  · subst hEq
    simp only [sub_self, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Matrix.one_apply_eq, Nat.cast_pow]
    have hLne : ((L : ℂ) ^ d) ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne L))
    exact inv_mul_cancel₀ hLne
  · simp only [Matrix.one_apply_ne hEq]
    have hne : ∃ j : Fin d, k₂ j - k₁ j ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hEq
      ext j
      exact (sub_eq_zero.mp (hall j)).symm
    rcases hne with ⟨j₀, hj₀⟩
    have hprod0 : (∏ j : Fin d, if k₂ j - k₁ j = 0 then (L : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    rw [hprod0, mul_zero]

private lemma fourierMatrix_transpose (d L : ℕ) [NeZero L] :
    (fourierMatrix d L)ᵀ = fourierMatrix d L := by
  ext x k
  simp only [Matrix.transpose_apply, fourierMatrix, torusMom]
  refine congr_arg (((((L ^ d : ℕ) : ℝ).sqrt : ℂ)⁻¹) * ·)
    (congr_arg Complex.exp (congr_arg (Complex.I * ·) ?_))
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congr_arg Complex.ofReal (by ring)

private lemma fourierMatrix_mul_conjTranspose (d L : ℕ) [NeZero L] :
    fourierMatrix d L * (fourierMatrix d L)ᴴ = 1 := by
  have h := congr_arg Matrix.transpose (fourierMatrix_conjTranspose_mul d L)
  rw [Matrix.transpose_mul, Matrix.transpose_one, fourierMatrix_transpose] at h
  have hconj : ((fourierMatrix d L)ᴴ)ᵀ = (fourierMatrix d L)ᴴ := by
    ext x k
    simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply]
    have := congr_fun (congr_fun (fourierMatrix_transpose d L) k) x
    simpa [Matrix.transpose_apply] using congr_arg star this
  rwa [hconj] at h

private lemma hoppingMatrix_mul_fourierMatrix {d L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    hoppingMatrix d L * fourierMatrix d L =
      fourierMatrix d L * Matrix.diagonal (fun k => (dispersion d (torusMom L k) : ℂ)) := by
  ext x k
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hoppingMatrix]
  have h1ne : (1 : ZMod L) ≠ (-1 : ZMod L) := by
    intro h
    have h2 : (2 : ZMod L) = 0 := by
      calc (2 : ZMod L) = 1 + 1 := by ring
        _ = 1 - (-1) := by ring
        _ = 0 := sub_eq_zero.mpr h
    have hdvd : L ∣ 2 := (ZMod.natCast_eq_zero_iff 2 L).mp (by simpa using h2)
    have hle : L ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h1ne0 : (1 : ZMod L) ≠ 0 := by
    intro h
    have hdvd : L ∣ 1 := (ZMod.natCast_eq_zero_iff 1 L).mp (by simpa using h)
    have hle : L ≤ 1 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hnbr_set : (Finset.univ.filter fun y : Torus d L => torusAdj x y) =
      Finset.univ.biUnion fun j : Fin d =>
        {Function.update x j (x j + 1), Function.update x j (x j - 1)} := by
    ext y
    rw [Finset.mem_filter, Finset.mem_biUnion]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, hne, hdir⟩
      refine ⟨j, ?_⟩
      rcases hdir with hplus | hminus
      · left; ext i; by_cases hi : i = j
        · subst hi; simp [hplus]
        · simp [Function.update_of_ne hi, hne i hi]
      · right; ext i; by_cases hi : i = j
        · subst hi; simp [eq_sub_of_add_eq hminus.symm]
        · simp [Function.update_of_ne hi, hne i hi]
    · rintro ⟨j, rfl | rfl⟩
      · exact ⟨j, fun i hi => by simp [Function.update_of_ne hi], Or.inl (by simp)⟩
      · exact ⟨j, fun i hi => by simp [Function.update_of_ne hi], Or.inr (by simp)⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin d)))
      (fun j : Fin d => ({Function.update x j (x j + 1), Function.update x j (x j - 1)} : Finset (Torus d L))) := by
    intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁ hy₂
    have hdiff1 : y j₁ ≠ x j₁ := by
      rcases hy₁ with rfl | rfl
      · simp [h1ne0]
      · simp [sub_eq_self, h1ne0]
    have hsame1 : y j₁ = x j₁ := by
      rcases hy₂ with rfl | rfl <;> simp [Function.update_of_ne hne]
    exact hdiff1 hsame1
  have hpair_ne : ∀ j : Fin d, Function.update x j (x j + 1) ≠ Function.update x j (x j - 1) := by
    intro j h
    have hj := congr_fun h j
    simp only [Function.update_self] at hj
    have : (1 : ZMod L) = -1 := by
      have := add_left_cancel (by simpa [sub_eq_add_neg] using hj : x j + 1 = x j + (-1))
      exact this
    exact h1ne this
  have hlhs : (∑ y : Torus d L, (if torusAdj x y then (-1 : ℂ) else 0) * fourierMatrix d L y k) =
      -∑ j : Fin d, (fourierMatrix d L (Function.update x j (x j + 1)) k +
          fourierMatrix d L (Function.update x j (x j - 1)) k) := by
    calc _ = ∑ y ∈ Finset.univ.filter (fun y => torusAdj x y), -fourierMatrix d L y k := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> simp
      _ = -(∑ y ∈ Finset.univ.biUnion (fun j : Fin d =>
            ({Function.update x j (x j + 1), Function.update x j (x j - 1)} : Finset (Torus d L))),
            fourierMatrix d L y k) := by
          rw [hnbr_set, Finset.sum_neg_distrib]
      _ = -∑ j : Fin d, (fourierMatrix d L (Function.update x j (x j + 1)) k +
            fourierMatrix d L (Function.update x j (x j - 1)) k) := by
          rw [Finset.sum_biUnion hdisj]
          congr 1
          refine Finset.sum_congr rfl fun j _ => Finset.sum_pair (hpair_ne j)
  rw [hlhs]
  have hstep : ∀ j : Fin d,
      fourierMatrix d L (Function.update x j (x j + 1)) k +
        fourierMatrix d L (Function.update x j (x j - 1)) k =
      fourierMatrix d L x k * (2 * (Real.cos (torusMom L k j) : ℂ)) := by
    intro j
    have hshift : ∀ s : ℤ,
        fourierMatrix d L (Function.update x j (x j + (s : ZMod L))) k =
        fourierMatrix d L x k * Complex.exp (Complex.I * ((torusMom L k j * (s : ℝ) : ℝ) : ℂ)) := by
      intro s
      simp only [fourierMatrix]
      rw [mul_assoc, ← Complex.exp_add]
      congr 1
      have hupd : ∑ i : Fin d, ((torusMom L k i * (((Function.update x j (x j + (s : ZMod L)) i).val : ℝ)) : ℝ) : ℂ) =
          (∑ i : Fin d, ((torusMom L k i * ((x i).val : ℝ) : ℝ) : ℂ)) -
            ((torusMom L k j * ((x j).val : ℝ) : ℝ) : ℂ) +
            ((torusMom L k j * (((x j + (s : ZMod L)).val : ℝ)) : ℝ) : ℂ) := by
        have h1 := Finset.add_sum_erase Finset.univ
          (fun i => ((torusMom L k i * (((Function.update x j (x j + (s : ZMod L)) i).val : ℝ)) : ℝ) : ℂ))
          (Finset.mem_univ j)
        have h2 := Finset.add_sum_erase Finset.univ
          (fun i => ((torusMom L k i * ((x i).val : ℝ) : ℝ) : ℂ))
          (Finset.mem_univ j)
        have heq : ∑ i ∈ Finset.univ.erase j,
            ((torusMom L k i * (((Function.update x j (x j + (s : ZMod L)) i).val : ℝ)) : ℝ) : ℂ) =
            ∑ i ∈ Finset.univ.erase j, ((torusMom L k i * ((x i).val : ℝ) : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [← h1, Function.update_self, heq]
        linear_combination h2
      rw [hupd]
      have hexp : Complex.exp (Complex.I * ((torusMom L k j * (((x j + (s : ZMod L)).val : ℝ)) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((torusMom L k j * (((x j).val : ℝ) + (s : ℝ)) : ℝ) : ℂ)) := by
        have hmod := fourier_exp_mod (L := L) (k j) (((x j).val : ℤ) + s)
        have hcast : (((((x j).val : ℤ) + s : ℤ) : ZMod L)) = x j + (s : ZMod L) := by simp
        rw [hcast] at hmod
        have hr1 : (2 * Real.pi / (L : ℝ)) * (((k j).val : ℝ) * ((((x j).val : ℤ) + s : ℤ) : ℝ)) =
            torusMom L k j * (((x j).val : ℝ) + (s : ℝ)) := by
          simp only [torusMom]; push_cast; ring
        have hr2 : (2 * Real.pi / (L : ℝ)) * (((k j).val : ℝ) * (((x j + (s : ZMod L)).val : ℝ))) =
            torusMom L k j * (((x j + (s : ZMod L)).val : ℝ)) := by
          simp only [torusMom]; ring
        rw [hr1, hr2] at hmod
        exact hmod.symm
      calc Complex.exp (Complex.I * ((∑ i, ((torusMom L k i * ((x i).val : ℝ) : ℝ) : ℂ)) -
              ((torusMom L k j * ((x j).val : ℝ) : ℝ) : ℂ) +
              ((torusMom L k j * (((x j + (s : ZMod L)).val : ℝ)) : ℝ) : ℂ)))
          = Complex.exp (Complex.I * ((∑ i, ((torusMom L k i * ((x i).val : ℝ) : ℝ) : ℂ)) -
              ((torusMom L k j * ((x j).val : ℝ) : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((torusMom L k j * (((x j + (s : ZMod L)).val : ℝ)) : ℝ) : ℂ)) := by
              rw [← Complex.exp_add]; congr 1; ring
        _ = Complex.exp (Complex.I * ((∑ i, ((torusMom L k i * ((x i).val : ℝ) : ℝ) : ℂ)) -
              ((torusMom L k j * ((x j).val : ℝ) : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((torusMom L k j * (((x j).val : ℝ) + (s : ℝ)) : ℝ) : ℂ)) := by
              rw [hexp]
        _ = Complex.exp (Complex.I * (∑ i, ((torusMom L k i * ((x i).val : ℝ) : ℝ) : ℂ)) +
              Complex.I * ((torusMom L k j * (s : ℝ) : ℝ) : ℂ)) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hp := hshift 1
    have hm := hshift (-1)
    simp only [Int.cast_one, Int.cast_neg, sub_eq_add_neg] at hp hm ⊢
    rw [hp, hm, ← mul_add]
    congr 1
    have hcos : (Real.cos (torusMom L k j) : ℂ) =
        (Complex.exp ((torusMom L k j : ℂ) * Complex.I) +
          Complex.exp (-(torusMom L k j : ℂ) * Complex.I)) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
    rw [hcos]
    have h1 : Complex.I * ((torusMom L k j * (1 : ℝ) : ℝ) : ℂ) = (torusMom L k j : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : Complex.I * ((torusMom L k j * (-1 : ℝ) : ℝ) : ℂ) = -(torusMom L k j : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, h2]
    ring
  simp_rw [hstep]
  rw [← Finset.mul_sum]
  unfold dispersion
  push_cast
  simp_rw [mul_comm (2 : ℂ)]
  rw [← Finset.sum_mul]
  ring

/-- **Free-gas diagonal identity (eq. (2.5))**: `0 ≤ γ ≤ 1` and
    `[(h - μ) γ - T s(γ)](x, x) = -p_L` for every `x ∈ Λ`. -/
theorem freeGasDM_diag_identity {d L : ℕ} [NeZero L] (hL : 3 ≤ L) (T : ℝ) (hT : 0 < T) (μ : ℝ) :
    IsOneParticleDM (freeGasDM d L T μ) ∧
    ∀ x : Torus d L,
      (((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) *
          freeGasDM d L T μ - (T : ℂ) • opBinEnt (freeGasDM d L T μ)) x x).re =
        -freePressureL d L T μ := by
  let U := fourierMatrix d L
  have hU1 : Uᴴ * U = 1 := fourierMatrix_conjTranspose_mul d L
  have hU2 : U * Uᴴ = 1 := fourierMatrix_mul_conjTranspose d L
  have hH : (hoppingMatrix d L).IsHermitian := hoppingMatrix_isHermitian d L
  have hdiagH : hoppingMatrix d L =
      U * Matrix.diagonal (fun k => (dispersion d (torusMom L k) : ℂ)) * Uᴴ := by
    calc hoppingMatrix d L = hoppingMatrix d L * (U * Uᴴ) := by rw [hU2, Matrix.mul_one]
      _ = (hoppingMatrix d L * U) * Uᴴ := by rw [Matrix.mul_assoc]
      _ = (U * Matrix.diagonal (fun k => (dispersion d (torusMom L k) : ℂ))) * Uᴴ := by
            rw [hoppingMatrix_mul_fourierMatrix hL]
  let g : ℝ → ℝ := fun e => (1 + Real.exp ((e - μ) / T))⁻¹
  have hg_mem : ∀ e : ℝ, 0 < g e ∧ g e < 1 := by
    intro e
    have hexp : 0 < Real.exp ((e - μ) / T) := Real.exp_pos _
    constructor
    · exact inv_pos.mpr (by linarith)
    · exact inv_lt_one_of_one_lt₀ (by linarith)
  have hγ_eq : freeGasDM d L T μ =
      U * Matrix.diagonal (fun k => (g (dispersion d (torusMom L k)) : ℂ)) * Uᴴ :=
    cfc_eq_unitary_diagonal hH (fun k => dispersion d (torusMom L k)) hU1 hU2 hdiagH g
  have hγ_herm : (freeGasDM d L T μ).IsHermitian := by
    rw [hγ_eq]
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
    ext i j
    simp only [Matrix.diagonal_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  have hDM : IsOneParticleDM (freeGasDM d L T μ) := by
    constructor
    · rw [hγ_eq]
      have hD : (Matrix.diagonal (fun k => (g (dispersion d (torusMom L k)) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro k
        exact_mod_cast le_of_lt (hg_mem _).1
      exact hD.mul_mul_conjTranspose_same U
    · have h1sub : 1 - freeGasDM d L T μ =
          U * Matrix.diagonal (fun k => ((1 - g (dispersion d (torusMom L k))) : ℂ)) * Uᴴ := by
        rw [hγ_eq]
        calc 1 - U * Matrix.diagonal (fun k => (g (dispersion d (torusMom L k)) : ℂ)) * Uᴴ
            = U * (1 : Matrix (Torus d L) (Torus d L) ℂ) * Uᴴ -
                U * Matrix.diagonal (fun k => (g (dispersion d (torusMom L k)) : ℂ)) * Uᴴ := by
              rw [Matrix.mul_one, hU2]
          _ = U * (1 - Matrix.diagonal (fun k => (g (dispersion d (torusMom L k)) : ℂ))) * Uᴴ := by
              rw [Matrix.mul_sub, Matrix.sub_mul]
          _ = U * Matrix.diagonal (fun k => ((1 - g (dispersion d (torusMom L k))) : ℂ)) * Uᴴ := by
              congr 2
              ext i j
              by_cases h : i = j <;> simp [h]
      rw [h1sub]
      have hD : (Matrix.diagonal (fun k => ((1 - g (dispersion d (torusMom L k))) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro k
        exact_mod_cast le_of_lt (sub_pos.mpr (hg_mem _).2)
      exact hD.mul_mul_conjTranspose_same U
  refine ⟨hDM, fun x => ?_⟩
  have hsγ_eq : opBinEnt (freeGasDM d L T μ) =
      U * Matrix.diagonal (fun k => (binEnt (g (dispersion d (torusMom L k))) : ℂ)) * Uᴴ :=
    cfc_eq_unitary_diagonal hγ_herm (fun k => g (dispersion d (torusMom L k))) hU1 hU2 hγ_eq binEnt
  have hscalar : ∀ e : ℝ,
      (e - μ) * g e - T * binEnt (g e) = -T * Real.log (1 + Real.exp (-(e - μ) / T)) := by
    intro e
    have hexp : 0 < Real.exp ((e - μ) / T) := Real.exp_pos _
    have hdenom : 0 < 1 + Real.exp ((e - μ) / T) := by linarith
    have hgpos : 0 < g e := (hg_mem e).1
    have h1mg : 1 - g e = Real.exp ((e - μ) / T) * g e := by
      dsimp [g]
      field_simp [ne_of_gt hdenom]
      ring
    have hlog1 : Real.log (1 - g e) = (e - μ) / T + Real.log (g e) := by
      rw [h1mg, Real.log_mul (ne_of_gt hexp) (ne_of_gt hgpos), Real.log_exp]
    have hlogg : Real.log (g e) = -Real.log (1 + Real.exp ((e - μ) / T)) := by
      dsimp [g]; rw [Real.log_inv]
    have hlog_neg : Real.log (1 + Real.exp (-(e - μ) / T)) =
        -(e - μ) / T + Real.log (1 + Real.exp ((e - μ) / T)) := by
      have hprod : 1 + Real.exp (-(e - μ) / T) =
          Real.exp (-(e - μ) / T) * (1 + Real.exp ((e - μ) / T)) := by
        rw [mul_add, mul_one, ← Real.exp_add]
        have : -(e - μ) / T + (e - μ) / T = 0 := by ring
        rw [this, Real.exp_zero, add_comm]
      rw [hprod, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hdenom), Real.log_exp]
    unfold binEnt
    rw [hlog1, hlogg, hlog_neg]
    field_simp [ne_of_gt hT]
    ring
  have hcomb :
      (hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) * freeGasDM d L T μ -
        (T : ℂ) • opBinEnt (freeGasDM d L T μ) =
      U * Matrix.diagonal (fun k =>
        ((-T * Real.log (1 + Real.exp (-(dispersion d (torusMom L k) - μ) / T)) : ℝ) : ℂ)) * Uᴴ := by
    have hHmu : hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ) =
        U * Matrix.diagonal (fun k => ((dispersion d (torusMom L k) - μ : ℝ) : ℂ)) * Uᴴ := by
      rw [hdiagH]
      calc U * Matrix.diagonal (fun k => (dispersion d (torusMom L k) : ℂ)) * Uᴴ -
            (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)
          = U * Matrix.diagonal (fun k => (dispersion d (torusMom L k) : ℂ)) * Uᴴ -
            U * ((μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) * Uᴴ := by
              rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU2]
        _ = U * (Matrix.diagonal (fun k => (dispersion d (torusMom L k) : ℂ)) -
              (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) * Uᴴ := by
              rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = U * Matrix.diagonal (fun k => ((dispersion d (torusMom L k) - μ : ℝ) : ℂ)) * Uᴴ := by
              congr 2; ext i j; by_cases h : i = j <;> simp [h]
    rw [hHmu, hsγ_eq, hγ_eq]
    have hmul :
        (U * Matrix.diagonal (fun k => ((dispersion d (torusMom L k) - μ : ℝ) : ℂ)) * Uᴴ) *
          (U * Matrix.diagonal (fun k => (g (dispersion d (torusMom L k)) : ℂ)) * Uᴴ) =
        U * Matrix.diagonal (fun k =>
          (((dispersion d (torusMom L k) - μ) * g (dispersion d (torusMom L k)) : ℝ) : ℂ)) * Uᴴ := by
      calc _ = U * Matrix.diagonal (fun k => ((dispersion d (torusMom L k) - μ : ℝ) : ℂ)) *
              (Uᴴ * U) * Matrix.diagonal (fun k => (g (dispersion d (torusMom L k)) : ℂ)) * Uᴴ := by
                simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun k => ((dispersion d (torusMom L k) - μ : ℝ) : ℂ)) *
              Matrix.diagonal (fun k => (g (dispersion d (torusMom L k)) : ℂ))) * Uᴴ := by
                rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by
                rw [Matrix.diagonal_mul_diagonal]
                congr 2; ext i j; by_cases h : i = j <;> simp [h]
    rw [hmul, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      exact_mod_cast hscalar (dispersion d (torusMom L i))
    · simp [h]
  rw [hcomb]
  have hdiag_entry : ∀ D : Torus d L → ℝ,
      ((U * Matrix.diagonal (fun k => (D k : ℂ)) * Uᴴ) x x).re =
        (∑ k : Torus d L, D k) / ((L ^ d : ℕ) : ℝ) := by
    intro D
    have hLd_pos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos L) d)
    have hmul_entry : (U * Matrix.diagonal (fun k => (D k : ℂ)) * Uᴴ) x x =
        ∑ k : Torus d L, U x k * (D k : ℂ) * star (U x k) := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hmul_entry, Complex.re_sum]
    have hterm : ∀ k : Torus d L,
        (U x k * (D k : ℂ) * star (U x k)).re = D k / ((L ^ d : ℕ) : ℝ) := by
      intro k
      have hnorm : U x k * star (U x k) = (((((L ^ d : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
        simp only [U, fourierMatrix, star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal,
          ← Complex.exp_conj, map_mul, Complex.conj_I, map_sum, neg_mul]
        have hsqrtC : ((((L ^ d : ℕ) : ℝ).sqrt : ℂ)⁻¹) * ((((L ^ d : ℕ) : ℝ).sqrt : ℂ)⁻¹) =
            (((((L ^ d : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hLd_pos),
            Complex.ofReal_inv]
        calc _ = (((((L ^ d : ℕ) : ℝ).sqrt : ℂ)⁻¹) * ((((L ^ d : ℕ) : ℝ).sqrt : ℂ)⁻¹)) *
              (Complex.exp (Complex.I * ∑ j, ((torusMom L k j * ((x j).val : ℝ) : ℝ) : ℂ)) *
                Complex.exp (-(Complex.I * ∑ j, ((torusMom L k j * ((x j).val : ℝ) : ℝ) : ℂ)))) := by ring
          _ = (((((L ^ d : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * 1 := by
              rw [hsqrtC, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
          _ = _ := mul_one _
      calc (U x k * (D k : ℂ) * star (U x k)).re
          = ((U x k * star (U x k)) * (D k : ℂ)).re := by congr 1; ring
        _ = ((((((L ^ d : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * (D k : ℂ)).re := by rw [hnorm]
        _ = D k / ((L ^ d : ℕ) : ℝ) := by
            rw [← Complex.ofReal_mul, Complex.ofReal_re, div_eq_inv_mul]
    simp_rw [hterm]
    rw [Finset.sum_div]
  rw [hdiag_entry]
  unfold freePressureL
  rw [← Finset.mul_sum]
  ring

/-- **Free-gas pressure bounds**: `p_0 - err(L) ≤ p_L ≤ p_0 + T log 2 + err(L)` uniformly on
    compact `K ⊆ (-2d, 2d)`. -/
theorem freePressureL_bounds (d : ℕ) (hd : 2 ≤ d) (K : Set ℝ) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ))) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ (L : ℕ) in Filter.atTop, ∀ (hL : 3 ≤ L),
        letI : NeZero L := neZeroOfThreeLe hL
        ∀ μ ∈ K, ∀ T : ℝ, 0 < T →
          freePressureZero d μ - ε ≤ freePressureL d L T μ ∧
          freePressureL d L T μ ≤ freePressureZero d μ + T * Real.log 2 + ε := by
  intro ε hε
  have hriem := (torus_free_band_riemann_convergence d hd K hK_comp hK_sub).2 ε hε
  filter_upwards [hriem] with L hL_riem hL
  letI : NeZero L := neZeroOfThreeLe hL
  intro μ hμ T hT
  have happrox := hL_riem hL μ hμ
  have hLd_pos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := by positivity
  have hpt : ∀ a : ℝ,
      max 0 (-a) ≤ T * Real.log (1 + Real.exp (-a / T)) ∧
      T * Real.log (1 + Real.exp (-a / T)) ≤ max 0 (-a) + T * Real.log 2 := by
    intro a
    by_cases ha : 0 ≤ a
    · have hmax : max 0 (-a) = 0 := max_eq_left (by linarith)
      rw [hmax]
      have hdiv : -a / T ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hT)
      have hexp_le : Real.exp (-a / T) ≤ 1 := Real.exp_le_one_iff.mpr hdiv
      have hexp_pos : 0 < Real.exp (-a / T) := Real.exp_pos _
      constructor
      · exact mul_nonneg (le_of_lt hT) (Real.log_nonneg (by linarith))
      · rw [zero_add]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (le_of_lt hT)
    · push_neg at ha
      have hmax : max 0 (-a) = -a := max_eq_right (by linarith)
      rw [hmax]
      have hprod : 1 + Real.exp (-a / T) = Real.exp (-a / T) * (1 + Real.exp (a / T)) := by
        rw [mul_add, mul_one, ← Real.exp_add]
        have : -a / T + a / T = 0 := by ring
        rw [this, Real.exp_zero, add_comm]
      have hexp_pos : 0 < Real.exp (a / T) := Real.exp_pos _
      have hexp_le : Real.exp (a / T) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (le_of_lt ha) (le_of_lt hT))
      have hlog : T * Real.log (1 + Real.exp (-a / T)) = -a + T * Real.log (1 + Real.exp (a / T)) := by
        rw [hprod, Real.log_mul (ne_of_gt (Real.exp_pos _)) (by linarith), Real.log_exp, mul_add]
        have : T * (-a / T) = -a := by field_simp [ne_of_gt hT]
        rw [this]
      rw [hlog]
      constructor
      · linarith [mul_nonneg (le_of_lt hT) (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + Real.exp (a / T)))]
      · linarith [mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith : 1 + Real.exp (a / T) ≤ 2)) (le_of_lt hT)]
  have hsum_lo :
      (∑ k : Torus d L, max 0 (μ - dispersion d (torusMom L k))) / ((L ^ d : ℕ) : ℝ) ≤
        freePressureL d L T μ := by
    unfold freePressureL
    rw [div_mul_eq_mul_div, Finset.mul_sum]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hLd_pos)
    refine Finset.sum_le_sum fun k _ => ?_
    have := (hpt (dispersion d (torusMom L k) - μ)).1
    simpa [neg_sub] using this
  have hsum_hi :
      freePressureL d L T μ ≤
        (∑ k : Torus d L, max 0 (μ - dispersion d (torusMom L k))) / ((L ^ d : ℕ) : ℝ) +
          T * Real.log 2 := by
    unfold freePressureL
    have hcard : ((Finset.univ : Finset (Torus d L)).card : ℝ) = ((L ^ d : ℕ) : ℝ) := by
      simp [Fintype.card_pi, ZMod.card]
    have hsum : ∑ k : Torus d L, T * Real.log (1 + Real.exp (-(dispersion d (torusMom L k) - μ) / T)) ≤
        (∑ k : Torus d L, max 0 (μ - dispersion d (torusMom L k))) +
          ((L ^ d : ℕ) : ℝ) * (T * Real.log 2) := by
      calc _ ≤ ∑ k : Torus d L, (max 0 (μ - dispersion d (torusMom L k)) + T * Real.log 2) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have := (hpt (dispersion d (torusMom L k) - μ)).2
              simpa [neg_sub] using this
        _ = (∑ k : Torus d L, max 0 (μ - dispersion d (torusMom L k))) +
              ((L ^ d : ℕ) : ℝ) * (T * Real.log 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    rw [div_mul_eq_mul_div, Finset.mul_sum]
    have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt hLd_pos)
    rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hLd_pos)] at hdiv
    exact hdiv
  rw [abs_le] at happrox
  constructor <;> linarith

private lemma posSemidef_quad_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (x y : ι) (a b : ℝ) :
    0 ≤ a ^ 2 * (M x x).re + 2 * a * b * (M x y).re + b ^ 2 * (M y y).re := by
  let v : ι → ℂ := (a : ℂ) • Pi.single x (1 : ℂ) + (b : ℂ) • Pi.single y (1 : ℂ)
  have hq := hM.re_dotProduct_nonneg v
  have hxy : (M y x).re = (M x y).re := by
    have := congr_arg Complex.re (congr_fun (congr_fun hM.isHermitian x) y)
    simpa [Matrix.conjTranspose_apply] using this
  have hbasis : ∀ i j : ι,
      (Pi.single i (1 : ℂ) : ι → ℂ) ⬝ᵥ M.mulVec (Pi.single j (1 : ℂ)) = M i j := by
    intro i j
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hstar_v : star v = (a : ℂ) • Pi.single x (1 : ℂ) + (b : ℂ) • Pi.single y (1 : ℂ) := by
    ext i
    simp [v, Pi.single_apply, apply_ite star]
  have heval : (star v ⬝ᵥ M.mulVec v) =
      (a : ℂ) * (a : ℂ) * M x x + (a : ℂ) * (b : ℂ) * M x y +
        (b : ℂ) * (a : ℂ) * M y x + (b : ℂ) * (b : ℂ) * M y y := by
    rw [hstar_v]
    dsimp only [v]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      hbasis, hbasis, hbasis, hbasis]
    simp only [smul_eq_mul]
    ring
  have hq' : 0 ≤ (star v ⬝ᵥ M.mulVec v).re := hq
  rw [heval] at hq'
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.ofReal_pow, zero_mul, sub_zero, mul_zero, add_zero, hxy] at hq'
  linarith [sq a, sq b]

private lemma torusAdj_card_le {d L : ℕ} [NeZero L] (x : Torus d L) :
    (Finset.univ.filter fun y : Torus d L => torusAdj x y).card ≤ 2 * d := by
  have hsub : (Finset.univ.filter fun y : Torus d L => torusAdj x y) ⊆
      Finset.univ.biUnion fun j : Fin d =>
        ({Function.update x j (x j + 1), Function.update x j (x j - 1)} : Finset (Torus d L)) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [Finset.mem_biUnion]
    rcases hy.2 with ⟨j, hne, hdir⟩
    refine ⟨j, Finset.mem_univ j, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hdir with hplus | hminus
    · left; ext i; by_cases hi : i = j
      · subst hi; simp [hplus]
      · simp [Function.update_of_ne hi, hne i hi]
    · right; ext i; by_cases hi : i = j
      · subst hi; simp [eq_sub_of_add_eq hminus.symm]
      · simp [Function.update_of_ne hi, hne i hi]
  calc (Finset.univ.filter fun y : Torus d L => torusAdj x y).card
      ≤ (Finset.univ.biUnion fun j : Fin d =>
          ({Function.update x j (x j + 1), Function.update x j (x j - 1)} : Finset (Torus d L))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j : Fin d,
          ({Function.update x j (x j + 1), Function.update x j (x j - 1)} : Finset (Torus d L)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin d, 2 := Finset.sum_le_sum fun j _ => Finset.card_le_two
    _ = 2 * d := by simp [mul_comm]

private lemma torus_zero_coord_card_le {d L : ℕ} [NeZero L] (hd : 1 ≤ d) :
    (Finset.univ.filter fun x : Torus d L => ∃ j : Fin d, x j = 0).card ≤ d * L ^ (d - 1) := by
  have hsub : (Finset.univ.filter fun x : Torus d L => ∃ j : Fin d, x j = 0) ⊆
      Finset.univ.biUnion fun j : Fin d => Finset.univ.filter fun x : Torus d L => x j = 0 := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rcases hx.2 with ⟨j, hj⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hj⟩⟩
  have hslice : ∀ j : Fin d, (Finset.univ.filter fun x : Torus d L => x j = 0).card ≤ L ^ (d - 1) := by
    intro j
    have hinj : Set.InjOn (fun (x : Torus d L) (i : {i : Fin d // i ≠ j}) => x i.1)
        ↑(Finset.univ.filter fun x : Torus d L => x j = 0) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      ext i
      by_cases hi : i = j
      · subst hi; rw [hx.2, hy.2]
      · exact congr_fun hxy ⟨i, hi⟩
    have hcard := Finset.card_le_card_of_injOn
      (fun (x : Torus d L) (i : {i : Fin d // i ≠ j}) => x i.1)
      (fun _ _ => Finset.mem_univ _) hinj
    have hfin : (Finset.univ : Finset ({i : Fin d // i ≠ j} → ZMod L)).card = L ^ (d - 1) := by
      simp only [Finset.card_univ, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
      have hsubcard : Fintype.card {i : Fin d // i ≠ j} = d - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      rw [hsubcard]
    rwa [hfin] at hcard
  calc (Finset.univ.filter fun x : Torus d L => ∃ j : Fin d, x j = 0).card
      ≤ (Finset.univ.biUnion fun j : Fin d => Finset.univ.filter fun x : Torus d L => x j = 0).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j : Fin d, (Finset.univ.filter fun x : Torus d L => x j = 0).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin d, L ^ (d - 1) := Finset.sum_le_sum fun j _ => hslice j
    _ = d * L ^ (d - 1) := by simp

private lemma torusAdj_iff_latticeAdj_of_ne_zero {d L : ℕ} [NeZero L]
    (x y : Torus d L) (hx : ∀ j : Fin d, x j ≠ 0) (hy : ∀ j : Fin d, y j ≠ 0) :
    torusAdj x y ↔ latticeAdj (fun j => ((x j).val : ℤ)) (fun j => ((y j).val : ℤ)) := by
  have hstep : ∀ a b : ZMod L, a ≠ 0 → b ≠ 0 →
      (b = a + 1 ↔ ((b.val : ℤ) = (a.val : ℤ) + 1)) := by
    intro a b ha hb
    constructor
    · intro h
      have hlt : a.val + 1 < L := by
        have h1 : a.val < L := ZMod.val_lt a
        by_contra hge
        have heq : a.val + 1 = L := by omega
        have hb0 : b = 0 := by
          rw [h, ← ZMod.natCast_zmod_val a, ← Nat.cast_one, ← Nat.cast_add, heq, ZMod.natCast_self]
        exact hb hb0
      have hval : b.val = a.val + 1 := by
        conv_lhs => rw [h, ← ZMod.natCast_zmod_val a,
          show (a.val : ZMod L) + 1 = ((a.val + 1 : ℕ) : ZMod L) by push_cast; rfl]
        exact ZMod.val_natCast_of_lt hlt
      exact_mod_cast hval
    · intro h
      have hval : b.val = a.val + 1 := by omega
      rw [← ZMod.natCast_zmod_val b, hval, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  unfold torusAdj latticeAdj
  constructor <;> rintro ⟨j, hne, hdir⟩ <;> refine ⟨j, fun i hi => ?_, ?_⟩
  · dsimp only; rw [hne i hi]
  · rcases hdir with h | h
    · exact Or.inl ((hstep (x j) (y j) (hx j) (hy j)).mp h)
    · exact Or.inr ((hstep (y j) (x j) (hy j) (hx j)).mp h)
  · have hEq : ((x i).val : ℤ) = ((y i).val : ℤ) := hne i hi
    have hval : (x i).val = (y i).val := Int.ofNat.inj hEq
    exact ZMod.val_injective L hval
  · rcases hdir with h | h
    · exact Or.inl ((hstep (x j) (y j) (hx j) (hy j)).mpr h)
    · exact Or.inr ((hstep (y j) (x j) (hy j) (hx j)).mpr h)

private lemma mem_latticeNeighbors_iff {d : ℕ} (x y : Lattice d) :
    y ∈ latticeNeighbors x ↔ latticeAdj x y := by
  unfold latticeNeighbors latticeAdj
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨j, rfl | rfl⟩
    · exact ⟨j, fun i hi => by simp [Function.update_of_ne hi], Or.inl (by simp)⟩
    · exact ⟨j, fun i hi => by simp [Function.update_of_ne hi], Or.inr (by simp)⟩
  · rintro ⟨j, hne, hdir⟩
    refine ⟨j, ?_⟩
    rcases hdir with h | h
    · left; ext i; by_cases hi : i = j
      · subst hi; simp [h]
      · simp [Function.update_of_ne hi, hne i hi]
    · right; ext i; by_cases hi : i = j
      · subst hi; simp; omega
      · simp [Function.update_of_ne hi, hne i hi]

set_option maxHeartbeats 1200000 in
/-- **Lemma 2.2 (Finite repulsion, torus).** For `d ≥ 2`, compact `K ⊆ (-2d, 2d)`, there exist
    `c_*, C > 0` depending only on `d, K` such that for `μ ∈ K`, `16d ≤ U ≤ ∞`, `L ≥ 3`,
    `W ⊆ Λ`, `ψ : Λ → [0, 1]`, and admissible `Γ` (`Γ 1_W = 0` at `U = ∞`), setting
    `D = ψ^2 1_Ω`, `Tr((h + U 1_W - μ) ψ Γ ψ)` satisfies the surface-energy lower bound minus
    `C L^{d-1}`, with the `U`-terms zero for `U = ∞`. -/
theorem lemma_2_2 (d : ℕ) (hd : 2 ≤ d) (K : Set ℝ) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ))) :
    ∃ c_star C : ℝ, 0 < c_star ∧ 0 < C ∧
      ∀ μ ∈ K, ∀ U : Repulsion, U.ge (16 * (d : ℝ)) →
        ∀ (L : ℕ) [NeZero L], 3 ≤ L →
          ∀ (W : Finset (Torus d L)) (ψ : Torus d L → ℝ),
            (∀ x : Torus d L, ψ x ∈ Set.Icc (0 : ℝ) 1) →
            ∀ (Γ : Matrix (Torus d L) (Torus d L) ℂ),
              AdmissibleDM U W Γ →
              let D : Torus d L → ℝ := fun x => if x ∉ W then (ψ x) ^ 2 else 0
              let uTerm : ℝ :=
                match U with
                | .finite u =>
                    -(8 * (d : ℝ) / u) *
                      (∑ x : Torus d L, ∑ y : Torus d L,
                        if x ∉ W ∧ y ∈ W ∧ torusAdj x y then (ψ x) ^ 2 else 0) +
                    (u / 2) * ∑ x ∈ W, (ψ x) ^ 2 * (Γ x x).re
                | .infinite => 0
              (-freePressureZero d μ * (∑ x : Torus d L, D x) +
                  c_star * torusGradSq D + uTerm - C * ((L ^ (d - 1) : ℕ) : ℝ)) ≤
                elecEnergy U μ W (diagReal ψ * Γ * diagReal ψ) := by
  obtain ⟨c_star, hc_star, h21⟩ := lemma_2_1 d hd K hK_comp hK_sub
  have hp_cont : Continuous (freePressureZero d) :=
    continuous_iff_continuousAt.mpr fun μ => ((free_band_properties d hd).2.2.2.2.1 μ).continuousAt
  obtain ⟨Mp, hMp⟩ := hK_comp.exists_bound_of_continuousOn hp_cont.continuousOn
  set M_p : ℝ := max Mp 0
  have hMp_bound : ∀ μ ∈ K, |freePressureZero d μ| ≤ M_p := fun μ hμ =>
    le_trans (by simpa [Real.norm_eq_abs] using hMp μ hμ) (le_max_left _ _)
  have hMp_nonneg : 0 ≤ M_p := le_max_right _ _
  refine ⟨c_star, 6 * ((d : ℝ) ^ 2) + M_p * (d : ℝ) + 2 * c_star * ((d : ℝ) ^ 2) + 1,
    hc_star, by positivity, ?_⟩
  intro μ hμ U hU L _ hL W ψ hψ Γ hΓ D uTerm
  have hμ_Ioo := hK_sub hμ
  have hμ_abs : |μ| ≤ 2 * (d : ℝ) := abs_le.mpr ⟨le_of_lt hμ_Ioo.1, le_of_lt hμ_Ioo.2⟩
  set G : Matrix (Torus d L) (Torus d L) ℂ := diagReal ψ * Γ * diagReal ψ
  have hG_psd : G.PosSemidef := by
    have h := hΓ.1.1.mul_mul_conjTranspose_same (diagReal ψ)
    rwa [(diagReal_isHermitian ψ).eq] at h
  have hG_le_psi2 : (Matrix.diagonal (fun x : Torus d L => (((ψ x) ^ 2 : ℝ) : ℂ)) - G).PosSemidef := by
    have h := hΓ.1.2.mul_mul_conjTranspose_same (diagReal ψ)
    rw [(diagReal_isHermitian ψ).eq] at h
    have heq : diagReal ψ * (1 - Γ) * diagReal ψ =
        Matrix.diagonal (fun x : Torus d L => (((ψ x) ^ 2 : ℝ) : ℂ)) - G := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      congr 1
      ext x y
      simp only [diagReal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hxy : x = y
      · subst hxy; simp [sq]
      · simp [hxy]
    rwa [heq] at h
  have hG_entry : ∀ x y : Torus d L, G x y = (ψ x : ℂ) * Γ x y * (ψ y : ℂ) := by
    intro x y
    simp only [G, diagReal, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]
  have hG_diag_re : ∀ x : Torus d L, (G x x).re = (ψ x) ^ 2 * (Γ x x).re := by
    intro x
    rw [hG_entry x x]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero]
    ring
  have hG_diag_bounds : ∀ x : Torus d L, 0 ≤ (G x x).re ∧ (G x x).re ≤ (ψ x) ^ 2 := by
    intro x
    have hx := isOneParticleDM_diag_bounds hΓ.1 x
    rw [hG_diag_re x]
    exact ⟨mul_nonneg (sq_nonneg _) hx.1, by nlinarith [sq_nonneg (ψ x)]⟩
  have hG_re_abs_le_one : ∀ x y : Torus d L, |(G y x).re| ≤ 1 := by
    intro x y
    rw [hG_entry y x]
    have hre : ((ψ y : ℂ) * Γ y x * (ψ x : ℂ)).re = ψ y * ψ x * (Γ y x).re := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero]
      ring
    rw [hre, abs_mul, abs_mul, abs_of_nonneg (hψ y).1, abs_of_nonneg (hψ x).1]
    have h1 := isOneParticleDM_re_abs_le_one hΓ.1 x y
    have h2 : ψ y * ψ x ≤ 1 := by nlinarith [(hψ y).1, (hψ y).2, (hψ x).1, (hψ x).2]
    nlinarith [abs_nonneg (Γ y x).re]
  -- Step 1: Decouple Ω = Wᶜ and W in elecEnergy U μ W G
  let G_Om_tr : ℝ :=
    (∑ x : Torus d L, ∑ y : Torus d L,
      if x ∉ W ∧ y ∉ W ∧ torusAdj x y then -(G y x).re else 0) -
    μ * ∑ x : Torus d L, if x ∉ W then (G x x).re else 0
  have hstep1 : G_Om_tr + uTerm ≤ elecEnergy U μ W G := by
    have hG_symm : ∀ x y : Torus d L, (G x y).re = (G y x).re := by
      intro x y
      have := congr_arg Complex.re (congr_fun (congr_fun hG_psd.isHermitian y) x)
      simpa [Matrix.conjTranspose_apply] using this
    have helec_expand :
        ((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) * G).trace.re =
        (∑ x : Torus d L, ∑ y : Torus d L, if torusAdj x y then -(G y x).re else 0) -
          μ * ∑ x : Torus d L, (G x x).re := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
        Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      congr 1
      · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, hoppingMatrix]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> simp
      · congr 1
        simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    cases U with
    | infinite =>
      have hzero_row : ∀ x ∈ W, ∀ y : Torus d L, G x y = 0 := by
        intro x hx y; rw [hG_entry, hΓ.2 rfl x hx y, mul_zero, zero_mul]
      have hzero_col : ∀ x : Torus d L, ∀ y ∈ W, G x y = 0 := by
        intro x y hy
        have h := congr_fun (congr_fun hG_psd.isHermitian x) y
        simp only [Matrix.conjTranspose_apply] at h
        rw [← h, hzero_row y hy x, star_zero]
      unfold elecEnergy
      rw [helec_expand, add_zero]
      dsimp only [uTerm, G_Om_tr]
      rw [add_zero]
      refine le_of_eq ?_
      congr 1
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        by_cases hx : x ∉ W <;> by_cases hy : y ∉ W <;> by_cases ha : torusAdj x y
        · simp [hx, hy, ha]
        · simp [hx, hy, ha]
        · push_neg at hy; simp [hx, hy, ha, hzero_row y hy x]
        · push_neg at hy; simp [hx, hy, ha]
        · push_neg at hx; simp [hx, hy, ha, hzero_col y x hx]
        · push_neg at hx; simp [hx, hy, ha]
        · push_neg at hx; simp [hx, hy, ha, hzero_col y x hx]
        · push_neg at hx; simp [hx, hy, ha]
      · congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∉ W
        · simp [hx]
        · push_neg at hx; simp [hx, hzero_row x hx x]
    | finite u =>
      have hu : 16 * (d : ℝ) ≤ u := hU
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hu_pos : (0 : ℝ) < u := by linarith
      unfold elecEnergy
      rw [helec_expand]
      dsimp only [uTerm, G_Om_tr]
      -- Split hopping sum into 4 blocks: (Ω,Ω), (Ω,W), (W,Ω), (W,W)
      have hhop_split :
          (∑ x : Torus d L, ∑ y : Torus d L, if torusAdj x y then -(G y x).re else 0) =
          (∑ x : Torus d L, ∑ y : Torus d L, if x ∉ W ∧ y ∉ W ∧ torusAdj x y then -(G y x).re else 0) +
          (∑ x : Torus d L, ∑ y : Torus d L, if x ∉ W ∧ y ∈ W ∧ torusAdj x y then -2 * (G x y).re else 0) +
          (∑ x : Torus d L, ∑ y : Torus d L, if x ∈ W ∧ y ∈ W ∧ torusAdj x y then -(G y x).re else 0) := by
        have hswap_OW :
            (∑ x : Torus d L, ∑ y : Torus d L, if x ∈ W ∧ y ∉ W ∧ torusAdj x y then -(G y x).re else 0) =
            (∑ x : Torus d L, ∑ y : Torus d L, if x ∉ W ∧ y ∈ W ∧ torusAdj x y then -(G x y).re else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          by_cases hx : x ∉ W <;> by_cases hy : y ∈ W <;> by_cases ha : torusAdj x y
          · have ha' := torusAdj_symm ha
            simp [hx, hy, ha, ha']
          · have ha' : ¬ torusAdj y x := fun h => ha (torusAdj_symm h)
            simp [hx, hy, ha, ha']
          all_goals simp [hx, hy]
        have hpt : ∀ x y : Torus d L,
            (if torusAdj x y then -(G y x).re else 0) =
            (if x ∉ W ∧ y ∉ W ∧ torusAdj x y then -(G y x).re else 0) +
            (if x ∉ W ∧ y ∈ W ∧ torusAdj x y then -(G x y).re else 0) +
            (if x ∈ W ∧ y ∉ W ∧ torusAdj x y then -(G y x).re else 0) +
            (if x ∈ W ∧ y ∈ W ∧ torusAdj x y then -(G y x).re else 0) := by
          intro x y
          by_cases hx : x ∈ W <;> by_cases hy : y ∈ W <;> by_cases ha : torusAdj x y <;>
            simp [hx, hy, ha, hG_symm x y]
        calc (∑ x : Torus d L, ∑ y : Torus d L, if torusAdj x y then -(G y x).re else 0)
            = (∑ x : Torus d L, ∑ y : Torus d L, if x ∉ W ∧ y ∉ W ∧ torusAdj x y then -(G y x).re else 0) +
              (∑ x : Torus d L, ∑ y : Torus d L, if x ∉ W ∧ y ∈ W ∧ torusAdj x y then -(G x y).re else 0) +
              (∑ x : Torus d L, ∑ y : Torus d L, if x ∈ W ∧ y ∉ W ∧ torusAdj x y then -(G y x).re else 0) +
              (∑ x : Torus d L, ∑ y : Torus d L, if x ∈ W ∧ y ∈ W ∧ torusAdj x y then -(G y x).re else 0) := by
              simp_rw [hpt, Finset.sum_add_distrib]
          _ = _ := by
              rw [hswap_OW]
              have h2 :
                  (∑ x : Torus d L, ∑ y : Torus d L, if x ∉ W ∧ y ∈ W ∧ torusAdj x y then -(G x y).re else 0) +
                  (∑ x : Torus d L, ∑ y : Torus d L, if x ∉ W ∧ y ∈ W ∧ torusAdj x y then -(G x y).re else 0) =
                  ∑ x : Torus d L, ∑ y : Torus d L, if x ∉ W ∧ y ∈ W ∧ torusAdj x y then -2 * (G x y).re else 0 := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun y _ => ?_
                split_ifs <;> ring
              linarith
      -- Bound cross term (Ω, W)
      have hcross :
          -(8 * (d : ℝ) / u) *
            (∑ x : Torus d L, ∑ y : Torus d L,
              if x ∉ W ∧ y ∈ W ∧ torusAdj x y then (ψ x) ^ 2 else 0) -
          (u / 4) * ∑ y ∈ W, (G y y).re ≤
          ∑ x : Torus d L, ∑ y : Torus d L,
            if x ∉ W ∧ y ∈ W ∧ torusAdj x y then -2 * (G x y).re else 0 := by
        have hpt : ∀ x y : Torus d L,
            -(8 * (d : ℝ) / u) * (ψ x) ^ 2 - (u / (8 * (d : ℝ))) * (G y y).re ≤ -2 * (G x y).re := by
          intro x y
          have hq := posSemidef_quad_re hG_psd x y (8 * (d : ℝ)) (-u)
          have hdiv : 0 ≤ (8 * (d : ℝ) / u) * (G x x).re - 2 * (G x y).re +
              (u / (8 * (d : ℝ))) * (G y y).re := by
            have h8du : 0 < 8 * (d : ℝ) * u := by positivity
            have h1 := div_nonneg hq (le_of_lt h8du)
            have hid : ((8 * (d : ℝ)) ^ 2 * (G x x).re + 2 * (8 * (d : ℝ)) * (-u) * (G x y).re +
                (-u) ^ 2 * (G y y).re) / (8 * (d : ℝ) * u) =
                (8 * (d : ℝ) / u) * (G x x).re - 2 * (G x y).re +
                  (u / (8 * (d : ℝ))) * (G y y).re := by
              field_simp [ne_of_gt hd_pos, ne_of_gt hu_pos]; ring
            rwa [hid] at h1
          have hgx := (hG_diag_bounds x).2
          have hcoeff : 0 ≤ 8 * (d : ℝ) / u := by positivity
          have hmul := mul_le_mul_of_nonneg_left hgx hcoeff
          linarith
        have hsum_le :
            ∑ x : Torus d L, ∑ y : Torus d L,
              (if x ∉ W ∧ y ∈ W ∧ torusAdj x y then
                -(8 * (d : ℝ) / u) * (ψ x) ^ 2 - (u / (8 * (d : ℝ))) * (G y y).re else 0) ≤
            ∑ x : Torus d L, ∑ y : Torus d L,
              if x ∉ W ∧ y ∈ W ∧ torusAdj x y then -2 * (G x y).re else 0 := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
          split_ifs
          · exact hpt x y
          · exact le_rfl
        have hsplit_lhs :
            ∑ x : Torus d L, ∑ y : Torus d L,
              (if x ∉ W ∧ y ∈ W ∧ torusAdj x y then
                -(8 * (d : ℝ) / u) * (ψ x) ^ 2 - (u / (8 * (d : ℝ))) * (G y y).re else 0) =
            -(8 * (d : ℝ) / u) *
              (∑ x : Torus d L, ∑ y : Torus d L,
                if x ∉ W ∧ y ∈ W ∧ torusAdj x y then (ψ x) ^ 2 else 0) -
            (u / (8 * (d : ℝ))) *
              (∑ y ∈ W, (G y y).re *
                ((Finset.univ.filter fun x : Torus d L => x ∉ W ∧ torusAdj x y).card : ℝ)) := by
          have h1 : ∀ x y : Torus d L,
              (if x ∉ W ∧ y ∈ W ∧ torusAdj x y then
                -(8 * (d : ℝ) / u) * (ψ x) ^ 2 - (u / (8 * (d : ℝ))) * (G y y).re else 0) =
              (-(8 * (d : ℝ) / u) * if x ∉ W ∧ y ∈ W ∧ torusAdj x y then (ψ x) ^ 2 else 0) -
              ((u / (8 * (d : ℝ))) * if x ∉ W ∧ y ∈ W ∧ torusAdj x y then (G y y).re else 0) := by
            intro x y; split_ifs <;> ring
          simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
          congr 2
          rw [Finset.sum_comm]
          rw [← Finset.sum_subset (Finset.subset_univ W)]
          · refine Finset.sum_congr rfl fun y hy => ?_
            have h2 : ∑ x : Torus d L, (if x ∉ W ∧ y ∈ W ∧ torusAdj x y then (G y y).re else 0) =
                ∑ x ∈ Finset.univ.filter (fun x : Torus d L => x ∉ W ∧ torusAdj x y), (G y y).re := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun x _ => by simp [hy]
            rw [h2, Finset.sum_const, nsmul_eq_mul, mul_comm]
          · intro y _ hy
            refine Finset.sum_eq_zero fun x _ => by simp [hy]
        have hdeg_W :
            ∑ y ∈ W, (G y y).re *
              ((Finset.univ.filter fun x : Torus d L => x ∉ W ∧ torusAdj x y).card : ℝ) ≤
            (2 * (d : ℝ)) * ∑ y ∈ W, (G y y).re := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun y _ => ?_
          have hcard : (Finset.univ.filter fun x : Torus d L => x ∉ W ∧ torusAdj x y).card ≤ 2 * d := by
            calc _ ≤ (Finset.univ.filter fun x : Torus d L => torusAdj y x).card := by
                    refine Finset.card_le_card fun x hx => ?_
                    rw [Finset.mem_filter] at hx ⊢
                    exact ⟨Finset.mem_univ _, torusAdj_symm hx.2.2⟩
              _ ≤ 2 * d := torusAdj_card_le y
          have hcardR : ((Finset.univ.filter fun x : Torus d L => x ∉ W ∧ torusAdj x y).card : ℝ) ≤
              2 * (d : ℝ) := by exact_mod_cast hcard
          have hgy := (hG_diag_bounds y).1
          nlinarith
        have hcoeff2 : 0 ≤ u / (8 * (d : ℝ)) := by positivity
        have hmul_deg : (u / (8 * (d : ℝ))) *
            (∑ y ∈ W, (G y y).re *
              ((Finset.univ.filter fun x : Torus d L => x ∉ W ∧ torusAdj x y).card : ℝ)) ≤
            (u / 4) * ∑ y ∈ W, (G y y).re := by
          have : (u / (8 * (d : ℝ))) * (2 * (d : ℝ)) = u / 4 := by
            field_simp [ne_of_gt hd_pos]; ring
          calc _ ≤ (u / (8 * (d : ℝ))) * ((2 * (d : ℝ)) * ∑ y ∈ W, (G y y).re) :=
                mul_le_mul_of_nonneg_left hdeg_W hcoeff2
            _ = (u / 4) * ∑ y ∈ W, (G y y).re := by rw [← mul_assoc, this]
        rw [hsplit_lhs] at hsum_le
        linarith
      -- Bound (W, W) hopping block: ≥ -2d ∑_{x∈W} (G x x).re
      have hWW :
          -(2 * (d : ℝ)) * ∑ x ∈ W, (G x x).re ≤
          ∑ x : Torus d L, ∑ y : Torus d L,
            if x ∈ W ∧ y ∈ W ∧ torusAdj x y then -(G y x).re else 0 := by
        have hpt : ∀ x y : Torus d L,
            -(1 / 2 : ℝ) * ((G x x).re + (G y y).re) ≤ -(G y x).re := by
          intro x y
          have hq := posSemidef_quad_re hG_psd x y 1 (-1)
          rw [hG_symm x y] at hq
          linarith
        have hsum_le :
            ∑ x : Torus d L, ∑ y : Torus d L,
              (if x ∈ W ∧ y ∈ W ∧ torusAdj x y then -(1 / 2 : ℝ) * ((G x x).re + (G y y).re) else 0) ≤
            ∑ x : Torus d L, ∑ y : Torus d L,
              if x ∈ W ∧ y ∈ W ∧ torusAdj x y then -(G y x).re else 0 := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
          split_ifs
          · exact hpt x y
          · exact le_rfl
        have hsym :
            ∑ x : Torus d L, ∑ y : Torus d L,
              (if x ∈ W ∧ y ∈ W ∧ torusAdj x y then (G y y).re else 0) =
            ∑ x : Torus d L, ∑ y : Torus d L,
              (if x ∈ W ∧ y ∈ W ∧ torusAdj x y then (G x x).re else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          by_cases hx : x ∈ W <;> by_cases hy : y ∈ W <;> by_cases ha : torusAdj x y
          · simp [hx, hy, ha, torusAdj_symm ha]
          · have ha' : ¬ torusAdj y x := fun h => ha (torusAdj_symm h)
            simp [hx, hy, ha, ha']
          all_goals simp [hx, hy]
        have hcomb :
            ∑ x : Torus d L, ∑ y : Torus d L,
              (if x ∈ W ∧ y ∈ W ∧ torusAdj x y then -(1 / 2 : ℝ) * ((G x x).re + (G y y).re) else 0) =
            -∑ x ∈ W, (G x x).re *
              ((Finset.univ.filter fun y : Torus d L => y ∈ W ∧ torusAdj x y).card : ℝ) := by
          have h1 : ∀ x y : Torus d L,
              (if x ∈ W ∧ y ∈ W ∧ torusAdj x y then -(1 / 2 : ℝ) * ((G x x).re + (G y y).re) else 0) =
              -(1 / 2 : ℝ) * (if x ∈ W ∧ y ∈ W ∧ torusAdj x y then (G x x).re else 0) +
              -(1 / 2 : ℝ) * (if x ∈ W ∧ y ∈ W ∧ torusAdj x y then (G y y).re else 0) := by
            intro x y; split_ifs <;> ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hsym]
          have h2 : ∑ x : Torus d L, ∑ y : Torus d L,
              (if x ∈ W ∧ y ∈ W ∧ torusAdj x y then (G x x).re else 0) =
              ∑ x ∈ W, (G x x).re *
                ((Finset.univ.filter fun y : Torus d L => y ∈ W ∧ torusAdj x y).card : ℝ) := by
            rw [← Finset.sum_subset (Finset.subset_univ W)]
            · refine Finset.sum_congr rfl fun x hx => ?_
              have h3 : ∑ y : Torus d L, (if x ∈ W ∧ y ∈ W ∧ torusAdj x y then (G x x).re else 0) =
                  ∑ y ∈ Finset.univ.filter (fun y : Torus d L => y ∈ W ∧ torusAdj x y), (G x x).re := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun y _ => by simp [hx]
              rw [h3, Finset.sum_const, nsmul_eq_mul, mul_comm]
            · intro x _ hx
              exact Finset.sum_eq_zero fun y _ => by simp [hx]
          rw [h2]; ring
        have hdeg_WW :
            ∑ x ∈ W, (G x x).re *
              ((Finset.univ.filter fun y : Torus d L => y ∈ W ∧ torusAdj x y).card : ℝ) ≤
            (2 * (d : ℝ)) * ∑ x ∈ W, (G x x).re := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          have hcard : (Finset.univ.filter fun y : Torus d L => y ∈ W ∧ torusAdj x y).card ≤ 2 * d :=
            le_trans (Finset.card_le_card fun y hy => by
              rw [Finset.mem_filter] at hy ⊢; exact ⟨Finset.mem_univ _, hy.2.2⟩) (torusAdj_card_le x)
          have hcardR : ((Finset.univ.filter fun y : Torus d L => y ∈ W ∧ torusAdj x y).card : ℝ) ≤
              2 * (d : ℝ) := by exact_mod_cast hcard
          nlinarith [(hG_diag_bounds x).1]
        rw [hcomb] at hsum_le
        linarith
      -- Split -μ ∑ (G x x).re into x ∉ W and x ∈ W
      have hmu_split :
          ∑ x : Torus d L, (G x x).re =
          (∑ x : Torus d L, if x ∉ W then (G x x).re else 0) + ∑ x ∈ W, (G x x).re := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Torus d L => x ∉ W)]
        congr 1
        · rw [Finset.sum_filter]
        · have : Finset.univ.filter (fun x : Torus d L => ¬ x ∉ W) = W := by ext x; simp
          rw [this]
      have hG_W_nonneg : 0 ≤ ∑ x ∈ W, (G x x).re :=
        Finset.sum_nonneg fun x _ => (hG_diag_bounds x).1
      have hG_W_eq : ∑ x ∈ W, (G x x).re = ∑ x ∈ W, (ψ x) ^ 2 * (Γ x x).re :=
        Finset.sum_congr rfl fun x _ => hG_diag_re x
      have hmu_W : -(2 * (d : ℝ)) * ∑ x ∈ W, (G x x).re ≤ -μ * ∑ x ∈ W, (G x x).re := by
        nlinarith [(abs_le.mp hμ_abs).2]
      rw [hhop_split, hmu_split]
      rw [hG_W_eq] at hcross hWW hmu_W hG_W_nonneg ⊢
      have hcoeff : u / 2 ≤ u - 2 * (d : ℝ) - 2 * (d : ℝ) - u / 4 := by linarith
      nlinarith
  -- Step 2: Zero out the coordinate hyperplanes {x : ∃ j, x j = 0} and apply Lemma 2.1 on ℤ^d
  let B_int : Finset (Torus d L) := Finset.univ.filter fun x : Torus d L => ∀ j : Fin d, x j ≠ 0
  let B_bdry : Finset (Torus d L) := Finset.univ.filter fun x : Torus d L => ∃ j : Fin d, x j = 0
  have hB_compl : ∀ x : Torus d L, x ∉ B_int ↔ x ∈ B_bdry := by
    intro x; simp [B_int, B_bdry]
  have hB_card : (B_bdry.card : ℝ) ≤ (d : ℝ) * ((L ^ (d - 1) : ℕ) : ℝ) := by
    have h := torus_zero_coord_card_le (d := d) (L := L) (by omega)
    exact_mod_cast h
  let emb : Torus d L → Lattice d := fun x j => ((x j).val : ℤ)
  have hemb_inj : Function.Injective emb := by
    intro x y hxy
    ext j
    have hj : ((x j).val : ℤ) = ((y j).val : ℤ) := congr_fun hxy j
    exact ZMod.val_injective L (Int.ofNat.inj hj)
  let S : Finset (Lattice d) := B_int.image emb
  let D_lat : Lattice d → ℝ := fun z =>
    if h : ∃ x ∈ B_int, emb x = z then D (Classical.choose h) else 0
  have hD_lat_emb : ∀ x ∈ B_int, D_lat (emb x) = D x := by
    intro x hx
    have hex : ∃ y ∈ B_int, emb y = emb x := ⟨x, hx, rfl⟩
    simp only [D_lat, hex, ↓reduceDIte]
    have hch := Classical.choose_spec hex
    rw [hemb_inj hch.2]
  have hD_lat_supp : ∀ z : Lattice d, z ∉ S → D_lat z = 0 := by
    intro z hz
    have hnex : ¬ ∃ x ∈ B_int, emb x = z := by
      rintro ⟨x, hx, rfl⟩; exact hz (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    simp [D_lat, hnex]
  have hD_bounds : ∀ x : Torus d L, D x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    dsimp only [D]
    by_cases hx : x ∉ W
    · simp only [hx, ↓reduceIte]
      exact ⟨sq_nonneg _, by
        calc (ψ x) ^ 2 = ψ x * ψ x := sq (ψ x)
          _ ≤ 1 * 1 := mul_le_mul (hψ x).2 (hψ x).2 (hψ x).1 zero_le_one
          _ = 1 := one_mul 1⟩
    · simp only [hx, ↓reduceIte]
      exact ⟨le_rfl, zero_le_one⟩
  have hD_lat_bounds : ∀ z : Lattice d, D_lat z ∈ Set.Icc (0 : ℝ) 1 := by
    intro z
    dsimp only [D_lat]
    split_ifs
    · exact hD_bounds _
    · exact ⟨le_rfl, zero_le_one⟩
  -- Pullback map invEmb : S → Torus d L
  have hS_ex : ∀ z : S, ∃ x ∈ B_int, emb x = z.1 := fun z => Finset.mem_image.mp z.2
  let invEmb : S → Torus d L := fun z => Classical.choose (hS_ex z)
  have hinv_mem : ∀ z : S, invEmb z ∈ B_int := fun z => (Classical.choose_spec (hS_ex z)).1
  have hinv_emb : ∀ z : S, emb (invEmb z) = z.1 := fun z => (Classical.choose_spec (hS_ex z)).2
  have hinv_left : ∀ x (hx : x ∈ B_int), invEmb ⟨emb x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩ = x :=
    fun x hx => hemb_inj (hinv_emb ⟨emb x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩)
  -- Equivalence e : {x // x ∈ B_int} ≃ S
  let e : {x : Torus d L // x ∈ B_int} ≃ S :=
    { toFun := fun x => ⟨emb x.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun z => ⟨invEmb z, hinv_mem z⟩
      left_inv := fun x => Subtype.ext (hinv_left x.1 x.2)
      right_inv := fun z => Subtype.ext (hinv_emb z) }
  -- Define G_lat on S: (projMatrix (Wᶜ) * G * projMatrix (Wᶜ)) pulled back along invEmb
  let G_Om : Matrix (Torus d L) (Torus d L) ℂ :=
    fun x y => if x ∉ W ∧ y ∉ W then G x y else 0
  have hG_Om_eq : G_Om = projMatrix (Finset.univ \ W) * G * projMatrix (Finset.univ \ W) := by
    ext x y
    simp only [G_Om, projMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    by_cases hx : x ∉ W <;> by_cases hy : y ∉ W <;> simp [hx, hy]
  have hG_Om_psd : G_Om.PosSemidef := by
    rw [hG_Om_eq]
    have h := hG_psd.mul_mul_conjTranspose_same (projMatrix (Finset.univ \ W))
    rwa [(projMatrix_isHermitian _).eq] at h
  have hG_Om_le_D : (Matrix.diagonal (fun x : Torus d L => (D x : ℂ)) - G_Om).PosSemidef := by
    have h := hG_le_psi2.mul_mul_conjTranspose_same (projMatrix (Finset.univ \ W))
    rw [(projMatrix_isHermitian _).eq] at h
    have heq : projMatrix (Finset.univ \ W) *
        (Matrix.diagonal (fun x : Torus d L => (((ψ x) ^ 2 : ℝ) : ℂ)) - G) *
        projMatrix (Finset.univ \ W) =
        Matrix.diagonal (fun x : Torus d L => (D x : ℂ)) - G_Om := by
      rw [Matrix.mul_sub, Matrix.sub_mul, ← hG_Om_eq]
      congr 1
      ext x y
      simp only [projMatrix, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Finset.mem_sdiff,
        Finset.mem_univ, true_and, D]
      by_cases hxy : x = y
      · subst hxy; by_cases hx : x ∉ W <;> simp [hx]
      · simp [hxy]
    rwa [heq] at h
  let G_lat : Matrix S S ℂ := fun z w => G_Om (invEmb z) (invEmb w)
  have hlift_psd : ∀ M : Matrix (Torus d L) (Torus d L) ℂ, M.PosSemidef →
      (Matrix.of fun z w : S => M (invEmb z) (invEmb w)).PosSemidef := by
    intro M hM
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
    refine ⟨?_, fun v => ?_⟩
    · ext z w
      have h := congr_fun (congr_fun hM.1 (invEmb z)) (invEmb w)
      simpa [Matrix.conjTranspose_apply] using h
    · let v' : Torus d L → ℂ := fun x =>
        if hx : x ∈ B_int then v ⟨emb x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩ else 0
      have hq := hM.2 v'
      have heq : star v' ⬝ᵥ M.mulVec v' =
          star v ⬝ᵥ (Matrix.of fun z w : S => M (invEmb z) (invEmb w)).mulVec v := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply]
        have h1 : ∑ x : Torus d L, star (v' x) * ∑ y : Torus d L, M x y * v' y =
            ∑ x : {x : Torus d L // x ∈ B_int},
              star (v' x.1) * ∑ y : {y : Torus d L // y ∈ B_int}, M x.1 y.1 * v' y.1 := by
          symm
          rw [Finset.sum_coe_sort B_int
            (fun x => star (v' x) * ∑ y : {y : Torus d L // y ∈ B_int}, M x y.1 * v' y.1)]
          rw [← Finset.sum_subset (Finset.subset_univ B_int)]
          · refine Finset.sum_congr rfl fun x hx => ?_
            congr 1
            rw [Finset.sum_coe_sort B_int (fun y => M x y * v' y)]
            rw [← Finset.sum_subset (Finset.subset_univ B_int)]
            intro y _ hy; simp [v', hy]
          · intro x _ hx; simp [v', hx]
        rw [h1]
        refine Fintype.sum_equiv e _
          (fun z : S => star (v z) * ∑ w : S, M (invEmb z) (invEmb w) * v w) ?_
        intro x
        have he1 : invEmb (e x) = x.1 := hinv_left x.1 x.2
        simp only [v', x.2, ↓reduceDIte]
        congr 1
        refine Fintype.sum_equiv e _ (fun w : S => M (invEmb (e x)) (invEmb w) * v w) ?_
        intro y
        have he2 : invEmb (e y) = y.1 := hinv_left y.1 y.2
        simp only [v', y.2, ↓reduceDIte, he1, he2]
        rfl
      rwa [← heq]
  have hG_lat_psd : G_lat.PosSemidef := hlift_psd G_Om hG_Om_psd
  have hG_lat_le : (Matrix.diagonal (fun z : S => (D_lat z.1 : ℂ)) - G_lat).PosSemidef := by
    have h := hlift_psd (Matrix.diagonal (fun x : Torus d L => (D x : ℂ)) - G_Om) hG_Om_le_D
    have heq : Matrix.diagonal (fun z : S => (D_lat z.1 : ℂ)) - G_lat =
        Matrix.of fun z w : S =>
          (Matrix.diagonal (fun x : Torus d L => (D x : ℂ)) - G_Om) (invEmb z) (invEmb w) := by
      ext z w
      change (Matrix.diagonal (fun z : S => (D_lat z.1 : ℂ))) z w - G_lat z w =
        (Matrix.diagonal (fun x : Torus d L => (D x : ℂ))) (invEmb z) (invEmb w) -
          G_Om (invEmb z) (invEmb w)
      by_cases hzw : z = w
      · subst hzw
        have hD := hD_lat_emb (invEmb z) (hinv_mem z)
        rw [hinv_emb z] at hD
        simp [Matrix.diagonal_apply, G_lat, hD]
      · have hne : invEmb z ≠ invEmb w := fun h => hzw (Subtype.ext (by rw [← hinv_emb z, ← hinv_emb w, h]))
        simp [Matrix.diagonal_apply, G_lat, hzw, hne]
    rwa [heq]
  have h21_app := h21 μ hμ S D_lat hD_lat_supp hD_lat_bounds G_lat hG_lat_psd hG_lat_le
  -- Compare the three quantities between B_int/S and Torus d L
  -- (a) latticeHopTrace μ S G_lat vs G_Om_tr
  have hhop_eq : latticeHopTrace μ S G_lat =
      (∑ x ∈ B_int, ∑ y ∈ B_int, if torusAdj x y then -(G_Om y x).re else 0) -
        μ * ∑ x ∈ B_int, (G_Om x x).re := by
    unfold latticeHopTrace
    rw [Complex.re_sum]
    simp only [Complex.re_sum, Matrix.trace, Matrix.diag_apply]
    congr 1
    · symm
      rw [← Finset.sum_coe_sort B_int
        (fun x => ∑ y ∈ B_int, if torusAdj x y then -(G_Om y x).re else 0)]
      refine Fintype.sum_equiv e
        (fun x : {x : Torus d L // x ∈ B_int} => ∑ y ∈ B_int, if torusAdj x.1 y then -(G_Om y x.1).re else 0)
        (fun z : S => ∑ w : S, ((if latticeAdj z.1 w.1 then (-1 : ℂ) else 0) * G_lat w z).re) ?_
      intro x
      rw [← Finset.sum_coe_sort B_int (fun y => if torusAdj x.1 y then -(G_Om y x.1).re else 0)]
      refine Fintype.sum_equiv e
        (fun y : {y : Torus d L // y ∈ B_int} => if torusAdj x.1 y.1 then -(G_Om y.1 x.1).re else 0)
        (fun w : S => ((if latticeAdj (e x).1 w.1 then (-1 : ℂ) else 0) * G_lat w (e x)).re) ?_
      intro y
      have hne_x : ∀ j : Fin d, x.1 j ≠ 0 := (Finset.mem_filter.mp x.2).2
      have hne_y : ∀ j : Fin d, y.1 j ≠ 0 := (Finset.mem_filter.mp y.2).2
      have hadj : torusAdj x.1 y.1 ↔ latticeAdj (e x).1 (e y).1 :=
        torusAdj_iff_latticeAdj_of_ne_zero x.1 y.1 hne_x hne_y
      have hGeq : G_lat (e y) (e x) = G_Om y.1 x.1 := by
        dsimp only [G_lat]; rw [hinv_left y.1 y.2, hinv_left x.1 x.2]
      rw [hGeq]
      by_cases h : torusAdj x.1 y.1
      · simp [h, hadj.mp h]
      · have h' : ¬ latticeAdj (e x).1 (e y).1 := fun h1 => h (hadj.mpr h1)
        simp [h, h']
    · congr 1
      symm
      rw [← Finset.sum_coe_sort B_int (fun x => (G_Om x x).re)]
      refine Fintype.sum_equiv e (fun x : {x // x ∈ B_int} => (G_Om x.1 x.1).re)
        (fun z : S => (G_lat z z).re) ?_
      intro x
      dsimp only [G_lat]; rw [hinv_left x.1 x.2]
  have hbdry_pairs :
      ((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
        torusAdj p.1 p.2 ∧ (p.1 ∉ B_int ∨ p.2 ∉ B_int)).card ≤ 4 * d * B_bdry.card := by
    have hsub :
        ((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
          torusAdj p.1 p.2 ∧ (p.1 ∉ B_int ∨ p.2 ∉ B_int)) ⊆
        (B_bdry.biUnion fun x => (Finset.univ.filter fun y => torusAdj x y).image (fun y => (x, y))) ∪
        (B_bdry.biUnion fun y => (Finset.univ.filter fun x => torusAdj y x).image (fun x => (x, y))) := by
      rintro ⟨x, y⟩ hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion]
      rcases hp.2.2 with hx | hy
      · left
        refine ⟨x, (hB_compl x).mp hx, Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1⟩, rfl⟩⟩
      · right
        refine ⟨y, (hB_compl y).mp hy, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, torusAdj_symm hp.2.1⟩, rfl⟩⟩
    have hc1 : (B_bdry.biUnion fun x => (Finset.univ.filter fun y => torusAdj x y).image (fun y => (x, y))).card ≤
        2 * d * B_bdry.card := by
      calc _ ≤ ∑ x ∈ B_bdry, ((Finset.univ.filter fun y => torusAdj x y).image (fun y => (x, y))).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ x ∈ B_bdry, (Finset.univ.filter fun y => torusAdj x y).card :=
              Finset.sum_le_sum fun x _ => Finset.card_image_le
        _ ≤ ∑ _x ∈ B_bdry, (2 * d) := Finset.sum_le_sum fun x _ => torusAdj_card_le x
        _ = 2 * d * B_bdry.card := by simp [mul_comm]
    have hc2 : (B_bdry.biUnion fun y => (Finset.univ.filter fun x => torusAdj y x).image (fun x => (x, y))).card ≤
        2 * d * B_bdry.card := by
      calc _ ≤ ∑ y ∈ B_bdry, ((Finset.univ.filter fun x => torusAdj y x).image (fun x => (x, y))).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ y ∈ B_bdry, (Finset.univ.filter fun x => torusAdj y x).card :=
              Finset.sum_le_sum fun y _ => Finset.card_image_le
        _ ≤ ∑ _y ∈ B_bdry, (2 * d) := Finset.sum_le_sum fun y _ => torusAdj_card_le y
        _ = 2 * d * B_bdry.card := by simp [mul_comm]
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ 2 * d * B_bdry.card + 2 * d * B_bdry.card := add_le_add hc1 hc2
      _ = 4 * d * B_bdry.card := by ring
  have hbdry_pairsR :
      (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
        torusAdj p.1 p.2 ∧ (p.1 ∉ B_int ∨ p.2 ∉ B_int)).card : ℝ) ≤
      4 * ((d : ℝ) ^ 2) * ((L ^ (d - 1) : ℕ) : ℝ) := by
    have h1 : (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
        torusAdj p.1 p.2 ∧ (p.1 ∉ B_int ∨ p.2 ∉ B_int)).card : ℝ) ≤ 4 * (d : ℝ) * (B_bdry.card : ℝ) := by
      exact_mod_cast hbdry_pairs
    nlinarith
  have hhop_diff : latticeHopTrace μ S G_lat ≤ G_Om_tr + 6 * ((d : ℝ) ^ 2) * ((L ^ (d - 1) : ℕ) : ℝ) := by
    rw [hhop_eq]
    dsimp only [G_Om_tr]
    have h1 : (∑ x : Torus d L, ∑ y : Torus d L, if x ∉ W ∧ y ∉ W ∧ torusAdj x y then -(G y x).re else 0) =
        ∑ x : Torus d L, ∑ y : Torus d L, if torusAdj x y then -(G_Om y x).re else 0 := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      dsimp only [G_Om]
      by_cases hx : x ∉ W <;> by_cases hy : y ∉ W <;> by_cases ha : torusAdj x y <;> simp [hx, hy, ha]
    have h2 : (∑ x : Torus d L, if x ∉ W then (G x x).re else 0) =
        ∑ x : Torus d L, (G_Om x x).re := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [G_Om]; by_cases hx : x ∉ W <;> simp [hx]
    rw [h1, h2]
    have hhop_err :
        (∑ x ∈ B_int, ∑ y ∈ B_int, if torusAdj x y then -(G_Om y x).re else 0) -
        (∑ x : Torus d L, ∑ y : Torus d L, if torusAdj x y then -(G_Om y x).re else 0) ≤
        4 * ((d : ℝ) ^ 2) * ((L ^ (d - 1) : ℕ) : ℝ) := by
      have hsub_eq :
          (∑ x : Torus d L, ∑ y : Torus d L, if torusAdj x y then -(G_Om y x).re else 0) -
          (∑ x ∈ B_int, ∑ y ∈ B_int, if torusAdj x y then -(G_Om y x).re else 0) =
          ∑ p ∈ (Finset.univ.product Finset.univ).filter (fun p : Torus d L × Torus d L =>
            torusAdj p.1 p.2 ∧ (p.1 ∉ B_int ∨ p.2 ∉ B_int)), -(G_Om p.2 p.1).re := by
        have hB : (∑ x ∈ B_int, ∑ y ∈ B_int, if torusAdj x y then -(G_Om y x).re else 0) =
            ∑ x : Torus d L, ∑ y : Torus d L,
              if x ∈ B_int ∧ y ∈ B_int ∧ torusAdj x y then -(G_Om y x).re else 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ B_int)]
          · refine Finset.sum_congr rfl fun x hx => ?_
            rw [← Finset.sum_subset (Finset.subset_univ B_int)]
            · refine Finset.sum_congr rfl fun y hy => by simp [hx, hy]
            · intro y _ hy; simp [hy]
          · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
        rw [hB, ← Finset.sum_sub_distrib, Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hx : x ∈ B_int <;> by_cases hy : y ∈ B_int <;> by_cases ha : torusAdj x y <;>
          simp [hx, hy, ha]
      have habs :
          |(∑ x : Torus d L, ∑ y : Torus d L, if torusAdj x y then -(G_Om y x).re else 0) -
            (∑ x ∈ B_int, ∑ y ∈ B_int, if torusAdj x y then -(G_Om y x).re else 0)| ≤
          4 * ((d : ℝ) ^ 2) * ((L ^ (d - 1) : ℕ) : ℝ) := by
        rw [hsub_eq]
        calc _ ≤ ∑ p ∈ (Finset.univ.product Finset.univ).filter (fun p : Torus d L × Torus d L =>
                  torusAdj p.1 p.2 ∧ (p.1 ∉ B_int ∨ p.2 ∉ B_int)), |-(G_Om p.2 p.1).re| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p ∈ (Finset.univ.product Finset.univ).filter (fun p : Torus d L × Torus d L =>
                  torusAdj p.1 p.2 ∧ (p.1 ∉ B_int ∨ p.2 ∉ B_int)), (1 : ℝ) := by
              refine Finset.sum_le_sum fun p _ => ?_
              rw [abs_neg]; dsimp only [G_Om]
              split_ifs
              · exact hG_re_abs_le_one p.1 p.2
              · simp
          _ = _ := by simp
          _ ≤ _ := hbdry_pairsR
      linarith [(abs_le.mp habs).1]
    have hmu_err :
        (-μ * ∑ x ∈ B_int, (G_Om x x).re) - (-μ * ∑ x : Torus d L, (G_Om x x).re) ≤
        2 * ((d : ℝ) ^ 2) * ((L ^ (d - 1) : ℕ) : ℝ) := by
      have hdiff : (∑ x : Torus d L, (G_Om x x).re) - (∑ x ∈ B_int, (G_Om x x).re) =
          ∑ x ∈ B_bdry, (G_Om x x).re := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Torus d L => ∀ j : Fin d, x j ≠ 0)]
        have h1 : Finset.univ.filter (fun x : Torus d L => ¬ ∀ j : Fin d, x j ≠ 0) = B_bdry := by
          ext x; simp [B_bdry]
        rw [h1]; dsimp only [B_int]; ring
      have hsum_nonneg : 0 ≤ ∑ x ∈ B_bdry, (G_Om x x).re := by
        refine Finset.sum_nonneg fun x _ => ?_
        dsimp only [G_Om]; split_ifs
        · exact (hG_diag_bounds x).1
        · exact le_rfl
      have hsum_le : ∑ x ∈ B_bdry, (G_Om x x).re ≤ (B_bdry.card : ℝ) := by
        calc _ ≤ ∑ _x ∈ B_bdry, (1 : ℝ) := by
              refine Finset.sum_le_sum fun x _ => ?_
              dsimp only [G_Om]; split_ifs
              · exact le_trans (hG_diag_bounds x).2 (by
                  calc (ψ x) ^ 2 = ψ x * ψ x := sq (ψ x)
                    _ ≤ 1 * 1 := mul_le_mul (hψ x).2 (hψ x).2 (hψ x).1 zero_le_one
                    _ = 1 := one_mul 1)
              · exact zero_le_one
          _ = (B_bdry.card : ℝ) := by simp
      have hmul : μ * ∑ x ∈ B_bdry, (G_Om x x).re ≤ (2 * (d : ℝ)) * (B_bdry.card : ℝ) := by
        have := (abs_le.mp hμ_abs).2
        nlinarith
      have : (-μ * ∑ x ∈ B_int, (G_Om x x).re) - (-μ * ∑ x : Torus d L, (G_Om x x).re) =
          μ * ∑ x ∈ B_bdry, (G_Om x x).re := by rw [← hdiff]; ring
      nlinarith
    linarith
  -- (b) ∑ z ∈ S, D_lat z vs ∑ x : Torus d L, D x
  have hD_sum_eq : ∑ z ∈ S, D_lat z = ∑ x ∈ B_int, D x := by
    rw [Finset.sum_image (fun x _ y _ h => hemb_inj h)]
    exact Finset.sum_congr rfl fun x hx => hD_lat_emb x hx
  have hD_sum_diff :
      freePressureZero d μ * (∑ z ∈ S, D_lat z) ≤
      freePressureZero d μ * (∑ x : Torus d L, D x) +
        M_p * (d : ℝ) * ((L ^ (d - 1) : ℕ) : ℝ) := by
    rw [hD_sum_eq]
    have hdiff : (∑ x : Torus d L, D x) - (∑ x ∈ B_int, D x) = ∑ x ∈ B_bdry, D x := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Torus d L => ∀ j : Fin d, x j ≠ 0)]
      have h1 : Finset.univ.filter (fun x : Torus d L => ¬ ∀ j : Fin d, x j ≠ 0) = B_bdry := by
        ext x; simp [B_bdry]
      rw [h1]; dsimp only [B_int]; ring
    have hD_bdry_nonneg : 0 ≤ ∑ x ∈ B_bdry, D x :=
      Finset.sum_nonneg fun x _ => (hD_bounds x).1
    have hD_bdry_le : ∑ x ∈ B_bdry, D x ≤ (B_bdry.card : ℝ) := by
      calc _ ≤ ∑ _x ∈ B_bdry, (1 : ℝ) := Finset.sum_le_sum fun x _ => (hD_bounds x).2
        _ = (B_bdry.card : ℝ) := by simp
    have hp := (abs_le.mp (hMp_bound μ hμ)).1
    have hprod1 : -M_p * (B_bdry.card : ℝ) ≤ freePressureZero d μ * ∑ x ∈ B_bdry, D x := by
      have h1 : -M_p * ∑ x ∈ B_bdry, D x ≤ freePressureZero d μ * ∑ x ∈ B_bdry, D x :=
        mul_le_mul_of_nonneg_right hp hD_bdry_nonneg
      have h2 : -M_p * (B_bdry.card : ℝ) ≤ -M_p * ∑ x ∈ B_bdry, D x := by nlinarith
      linarith
    have hprod2 : -M_p * ((d : ℝ) * ((L ^ (d - 1) : ℕ) : ℝ)) ≤ -M_p * (B_bdry.card : ℝ) := by
      nlinarith
    have hlin : freePressureZero d μ * (∑ x : Torus d L, D x) -
        freePressureZero d μ * (∑ x ∈ B_int, D x) =
        freePressureZero d μ * ∑ x ∈ B_bdry, D x := by
      rw [← mul_sub, hdiff]
    linarith
  -- (c) torusGradSq D ≤ latticeGradSq S D_lat + 2 * d^2 * L^(d-1)
  have hgrad_le : torusGradSq D ≤ latticeGradSq S D_lat + 2 * ((d : ℝ) ^ 2) * ((L ^ (d - 1) : ℕ) : ℝ) := by
    have hint_le : (1 / 2 : ℝ) * ∑ x ∈ B_int, ∑ y ∈ B_int,
        (if torusAdj x y then (D x - D y) ^ 2 else 0) ≤ latticeGradSq S D_lat := by
      unfold latticeGradSq
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsub1 : S ⊆ S ∪ S.biUnion latticeNeighbors := Finset.subset_union_left
      calc ∑ x ∈ B_int, ∑ y ∈ B_int, (if torusAdj x y then (D x - D y) ^ 2 else 0)
          = ∑ z ∈ S, ∑ w ∈ S, if latticeAdj z w then (D_lat z - D_lat w) ^ 2 else 0 := by
            rw [Finset.sum_image (fun x _ y _ h => hemb_inj h)]
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [Finset.sum_image (fun x _ y _ h => hemb_inj h)]
            refine Finset.sum_congr rfl fun y hy => ?_
            have hadj : torusAdj x y ↔ latticeAdj (emb x) (emb y) :=
              torusAdj_iff_latticeAdj_of_ne_zero x y
                (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
            rw [hD_lat_emb x hx, hD_lat_emb y hy]
            by_cases h : torusAdj x y
            · simp only [h, hadj.mp h, ↓reduceIte]
            · have h' : ¬ latticeAdj (emb x) (emb y) := fun h1 => h (hadj.mpr h1)
              simp only [h, h', ↓reduceIte]
        _ ≤ ∑ z ∈ S, ∑ w ∈ latticeNeighbors z, (D_lat z - D_lat w) ^ 2 := by
            refine Finset.sum_le_sum fun z _ => ?_
            have h1 : (∑ w ∈ S, if latticeAdj z w then (D_lat z - D_lat w) ^ 2 else 0) =
                ∑ w ∈ S ∩ latticeNeighbors z, (D_lat z - D_lat w) ^ 2 := by
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext w
              simp [mem_latticeNeighbors_iff]
            rw [h1]
            exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              (fun _ _ _ => sq_nonneg _)
        _ ≤ ∑ z ∈ S ∪ S.biUnion latticeNeighbors, ∑ w ∈ latticeNeighbors z, (D_lat z - D_lat w) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub1
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hgrad_err :
        torusGradSq D - (1 / 2 : ℝ) * ∑ x ∈ B_int, ∑ y ∈ B_int,
          (if torusAdj x y then (D x - D y) ^ 2 else 0) ≤
        2 * ((d : ℝ) ^ 2) * ((L ^ (d - 1) : ℕ) : ℝ) := by
      unfold torusGradSq
      have hsub_eq :
          (∑ x : Torus d L, ∑ y : Torus d L, if torusAdj x y then (D x - D y) ^ 2 else 0) -
          (∑ x ∈ B_int, ∑ y ∈ B_int, if torusAdj x y then (D x - D y) ^ 2 else 0) =
          ∑ p ∈ (Finset.univ.product Finset.univ).filter (fun p : Torus d L × Torus d L =>
            torusAdj p.1 p.2 ∧ (p.1 ∉ B_int ∨ p.2 ∉ B_int)), (D p.1 - D p.2) ^ 2 := by
        have hB : (∑ x ∈ B_int, ∑ y ∈ B_int, if torusAdj x y then (D x - D y) ^ 2 else 0) =
            ∑ x : Torus d L, ∑ y : Torus d L,
              if x ∈ B_int ∧ y ∈ B_int ∧ torusAdj x y then (D x - D y) ^ 2 else 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ B_int)]
          · refine Finset.sum_congr rfl fun x hx => ?_
            rw [← Finset.sum_subset (Finset.subset_univ B_int)]
            · refine Finset.sum_congr rfl fun y hy => by simp [hx, hy]
            · intro y _ hy; simp [hy]
          · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
        rw [hB, ← Finset.sum_sub_distrib, Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hx : x ∈ B_int <;> by_cases hy : y ∈ B_int <;> by_cases ha : torusAdj x y <;>
          simp [hx, hy, ha]
      have hle :
          (∑ p ∈ (Finset.univ.product Finset.univ).filter (fun p : Torus d L × Torus d L =>
            torusAdj p.1 p.2 ∧ (p.1 ∉ B_int ∨ p.2 ∉ B_int)), (D p.1 - D p.2) ^ 2) ≤
          4 * ((d : ℝ) ^ 2) * ((L ^ (d - 1) : ℕ) : ℝ) := by
        calc _ ≤ ∑ _p ∈ (Finset.univ.product Finset.univ).filter (fun p : Torus d L × Torus d L =>
                  torusAdj p.1 p.2 ∧ (p.1 ∉ B_int ∨ p.2 ∉ B_int)), (1 : ℝ) := by
              refine Finset.sum_le_sum fun p _ => ?_
              have h1 := hD_bounds p.1
              have h2 := hD_bounds p.2
              have habs : |D p.1 - D p.2| ≤ 1 :=
                abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
              calc (D p.1 - D p.2) ^ 2 = |D p.1 - D p.2| ^ 2 := (sq_abs _).symm
                _ = |D p.1 - D p.2| * |D p.1 - D p.2| := sq _
                _ ≤ 1 * 1 := mul_le_mul habs habs (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
          _ = _ := by simp
          _ ≤ _ := hbdry_pairsR
      rw [← mul_sub, hsub_eq]
      linarith
    linarith
  have hLd_nonneg : (0 : ℝ) ≤ ((L ^ (d - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hc_grad : c_star * torusGradSq D ≤
      c_star * latticeGradSq S D_lat + 2 * c_star * ((d : ℝ) ^ 2) * ((L ^ (d - 1) : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hgrad_le (le_of_lt hc_star)
    linarith
  have hC_dist :
      (6 * ((d : ℝ) ^ 2) + M_p * (d : ℝ) + 2 * c_star * ((d : ℝ) ^ 2) + 1) * ((L ^ (d - 1) : ℕ) : ℝ) =
      6 * ((d : ℝ) ^ 2) * ((L ^ (d - 1) : ℕ) : ℝ) + M_p * (d : ℝ) * ((L ^ (d - 1) : ℕ) : ℝ) +
        2 * c_star * ((d : ℝ) ^ 2) * ((L ^ (d - 1) : ℕ) : ℝ) + ((L ^ (d - 1) : ℕ) : ℝ) := by ring
  linarith [hstep1, h21_app, hhop_diff, hD_sum_diff, hc_grad, hC_dist, hLd_nonneg]

private lemma binEnt_le_log_two {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    binEnt u ≤ Real.log 2 := by
  have hkl := kl_bernoulli_nonneg hu0 hu1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have h12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have h1m : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1m, h12] at hkl
  unfold binEnt
  linarith

private lemma trBinEnt_le_card_log_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : IsOneParticleDM M) :
    trBinEnt M ≤ (Fintype.card ι : ℝ) * Real.log 2 := by
  calc trBinEnt M ≤ ∑ i : ι, binEnt (M i i).re := trBinEnt_le_sum_diag hM
    _ ≤ ∑ _i : ι, Real.log 2 := Finset.sum_le_sum fun i _ =>
        binEnt_le_log_two (isOneParticleDM_diag_bounds hM i).1 (isOneParticleDM_diag_bounds hM i).2
    _ = (Fintype.card ι : ℝ) * Real.log 2 := by simp

private lemma torusGradSq_compl_ind {d L : ℕ} [NeZero L] (W : Finset (Torus d L)) :
    torusGradSq (fun x : Torus d L => if x ∉ W then (1 : ℝ) else 0) = (bdryCard W : ℝ) := by
  unfold torusGradSq bdryCard
  have hsplit : ∀ x y : Torus d L,
      (if torusAdj x y then ((if x ∉ W then (1 : ℝ) else 0) - (if y ∉ W then (1 : ℝ) else 0)) ^ 2 else 0) =
      (if x ∉ W ∧ y ∈ W ∧ torusAdj x y then (1 : ℝ) else 0) +
      (if x ∈ W ∧ y ∉ W ∧ torusAdj x y then (1 : ℝ) else 0) := by
    intro x y
    by_cases hx : x ∈ W <;> by_cases hy : y ∈ W <;> by_cases ha : torusAdj x y <;> simp [hx, hy, ha]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap :
      (∑ x : Torus d L, ∑ y : Torus d L, if x ∈ W ∧ y ∉ W ∧ torusAdj x y then (1 : ℝ) else 0) =
      (∑ x : Torus d L, ∑ y : Torus d L, if x ∉ W ∧ y ∈ W ∧ torusAdj x y then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hx : x ∉ W <;> by_cases hy : y ∈ W <;> by_cases ha : torusAdj x y
    · simp [hx, hy, ha, torusAdj_symm ha]
    · have ha' : ¬ torusAdj y x := fun h => ha (torusAdj_symm h)
      simp [hx, hy, ha, ha']
    all_goals simp [hx, hy]
  rw [hswap]
  have hcard :
      (∑ x : Torus d L, ∑ y : Torus d L, if x ∉ W ∧ y ∈ W ∧ torusAdj x y then (1 : ℝ) else 0) =
      (((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
        p.1 ∉ W ∧ p.2 ∈ W ∧ torusAdj p.1 p.2).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
    simp
  rw [hcard]; ring

/-- **A priori free-energy lower bound (eq. (3.4))**. -/
theorem apriori_freeEnergy_lower (d : ℕ) (hd : 2 ≤ d) (K : Set ℝ) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ))) :
    ∃ c_star U_ap C : ℝ, 0 < c_star ∧ 0 < U_ap ∧ 0 < C ∧
      ∀ μ ∈ K, ∀ (μh : ℝ) (U : Repulsion), U.ge U_ap →
        ∀ (T : ℝ), 0 < T →
          ∀ (L : ℕ) [NeZero L], 3 ≤ L →
            ∀ f : State d L U,
              let N : ℝ := ((L ^ d : ℕ) : ℝ)
              let g := heavyDensityFinite f
              let uPen : ℝ :=
                match U with
                | .finite u =>
                    (u / 2) * ∑ W : Finset (Torus d L), f.heavyLaw W *
                      ∑ x ∈ W, (f.dm W x x).re
                | .infinite => 0
              (-freePressureZero d μ * (1 - g) * N - μh * g * N +
                  (1 / 2 : ℝ) * c_star *
                    (∑ W : Finset (Torus d L), f.heavyLaw W * (bdryCard W : ℝ)) +
                  uPen - 2 * T * Real.log 2 * N - C * ((L ^ (d - 1) : ℕ) : ℝ)) ≤
                freeEnergyFunc d L U T μ μh f := by
  obtain ⟨c_star, C, hc_star, hC, h22⟩ := lemma_2_2 d hd K hK_comp hK_sub
  let U_ap : ℝ := max (16 * (d : ℝ)) (16 * (d : ℝ) / c_star)
  have hU_ap_pos : 0 < U_ap := lt_of_lt_of_le (by positivity : (0 : ℝ) < 16 * (d : ℝ)) (le_max_left _ _)
  refine ⟨c_star, U_ap, C, hc_star, hU_ap_pos, hC, ?_⟩
  intro μ hμ μh U hU T hT L _ hL f N g uPen
  have hU16 : U.ge (16 * (d : ℝ)) := by
    cases U with
    | finite u => exact le_trans (le_max_left _ _) hU
    | infinite => trivial
  have hN_card : (Fintype.card (Torus d L) : ℝ) = N := by
    simp [N, Fintype.card_pi, ZMod.card]
  have hN_pos : 0 < N := by
    dsimp [N]; exact Nat.cast_pos.mpr (pow_pos (NeZero.pos L) d)
  have hsh : shannonEnt f.heavyLaw ≤ N * Real.log 2 := by
    have hb := (shannonEnt_bounds f.heavyLaw f.heavyLaw_nonneg f.heavyLaw_sum Finset.univ).2
    have hm : marginalLaw f.heavyLaw Finset.univ = f.heavyLaw := by
      ext A; unfold marginalLaw; simp
    rw [hm, Finset.card_univ, hN_card] at hb
    exact hb
  let uPenW : Finset (Torus d L) → ℝ := fun W =>
    match U with
    | .finite u => (u / 2) * ∑ x ∈ W, (f.dm W x x).re
    | .infinite => 0
  have hsingle : ∀ W : Finset (Torus d L),
      -freePressureZero d μ * (N - (W.card : ℝ)) + (1 / 2 : ℝ) * c_star * (bdryCard W : ℝ) +
        uPenW W -
        C * ((L ^ (d - 1) : ℕ) : ℝ) - T * Real.log 2 * N - μh * (W.card : ℝ) ≤
      elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) - μh * (W.card : ℝ) := by
    intro W
    have h22W := h22 μ hμ U hU16 L hL W (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
      (f.dm W) (f.dm_admissible W)
    have hdiag1 : diagReal (fun _ : Torus d L => (1 : ℝ)) = 1 := by
      ext x y; simp [diagReal, Matrix.diagonal_apply, Matrix.one_apply]
    rw [hdiag1, Matrix.one_mul, Matrix.mul_one] at h22W
    have hDsum : (∑ x : Torus d L, if x ∉ W then ((1 : ℝ)) ^ 2 else 0) = N - (W.card : ℝ) := by
      have h1 : (∑ x : Torus d L, if x ∉ W then (1 : ℝ) else 0) = ((Finset.univ \ W).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext x; simp
      have h2 : (Finset.univ \ W).card + W.card = Fintype.card (Torus d L) := by
        rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset (Finset.subset_univ W),
          Finset.card_univ]
      have h2R : ((Finset.univ \ W).card : ℝ) + (W.card : ℝ) = N := by
        rw [← hN_card]; exact_mod_cast h2
      simp only [one_pow]
      linarith
    have hgrad : torusGradSq (fun x : Torus d L => if x ∉ W then ((1 : ℝ)) ^ 2 else 0) = (bdryCard W : ℝ) := by
      simpa only [one_pow] using torusGradSq_compl_ind W
    have hent : trBinEnt (f.dm W) ≤ N * Real.log 2 := by
      have h := trBinEnt_le_card_log_two (f.dm_admissible W).1
      rwa [hN_card] at h
    have hT_ent : T * trBinEnt (f.dm W) ≤ T * Real.log 2 * N := by
      have := mul_le_mul_of_nonneg_left hent (le_of_lt hT); linarith
    dsimp only [uPenW] at h22W ⊢
    rw [hDsum, hgrad] at h22W
    cases U with
    | infinite =>
      dsimp only at h22W ⊢
      have hbc : (0 : ℝ) ≤ (bdryCard W : ℝ) := Nat.cast_nonneg _
      nlinarith
    | finite u =>
      dsimp only at h22W ⊢
      have hu_ge : 16 * (d : ℝ) / c_star ≤ u := le_trans (le_max_right _ _) hU
      have hu_pos : 0 < u := lt_of_lt_of_le hU_ap_pos hU
      have h8du : 8 * (d : ℝ) / u ≤ (1 / 2 : ℝ) * c_star := by
        rw [div_le_iff₀ hu_pos]
        have := (div_le_iff₀ hc_star).mp hu_ge
        linarith
      have hbdry_sum : (∑ x : Torus d L, ∑ y : Torus d L,
          if x ∉ W ∧ y ∈ W ∧ torusAdj x y then ((1 : ℝ)) ^ 2 else 0) = (bdryCard W : ℝ) := by
        unfold bdryCard
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
        simp
      rw [hbdry_sum] at h22W
      simp only [one_pow, one_mul] at h22W
      have hbc : (0 : ℝ) ≤ (bdryCard W : ℝ) := Nat.cast_nonneg _
      nlinarith
  have havg := Finset.sum_le_sum fun W (_ : W ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hsingle W) (f.heavyLaw_nonneg W)
  have hsum_W : ∑ W : Finset (Torus d L), f.heavyLaw W * (W.card : ℝ) = g * N := by
    dsimp only [g, heavyDensityFinite]; exact (div_mul_cancel₀ _ (ne_of_gt hN_pos)).symm
  have hsum_compl : ∑ W : Finset (Torus d L), f.heavyLaw W * (N - (W.card : ℝ)) = (1 - g) * N := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, f.heavyLaw_sum, one_mul, hsum_W]
    ring
  have havg_lhs :
      ∑ W : Finset (Torus d L), f.heavyLaw W *
        (-freePressureZero d μ * (N - (W.card : ℝ)) + (1 / 2 : ℝ) * c_star * (bdryCard W : ℝ) +
          uPenW W -
          C * ((L ^ (d - 1) : ℕ) : ℝ) - T * Real.log 2 * N - μh * (W.card : ℝ)) =
      -freePressureZero d μ * (1 - g) * N - μh * g * N +
        (1 / 2 : ℝ) * c_star * (∑ W : Finset (Torus d L), f.heavyLaw W * (bdryCard W : ℝ)) +
        uPen - T * Real.log 2 * N - C * ((L ^ (d - 1) : ℕ) : ℝ) := by
    have hpt : ∀ W : Finset (Torus d L),
        f.heavyLaw W *
          (-freePressureZero d μ * (N - (W.card : ℝ)) + (1 / 2 : ℝ) * c_star * (bdryCard W : ℝ) +
            uPenW W -
            C * ((L ^ (d - 1) : ℕ) : ℝ) - T * Real.log 2 * N - μh * (W.card : ℝ)) =
        (-freePressureZero d μ) * (f.heavyLaw W * (N - (W.card : ℝ))) +
        ((1 / 2 : ℝ) * c_star) * (f.heavyLaw W * (bdryCard W : ℝ)) +
        f.heavyLaw W * uPenW W -
        f.heavyLaw W * (C * ((L ^ (d - 1) : ℕ) : ℝ)) -
        f.heavyLaw W * (T * Real.log 2 * N) -
        μh * (f.heavyLaw W * (W.card : ℝ)) := fun W => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      f.heavyLaw_sum, one_mul, hsum_compl, hsum_W]
    have hu_eq : ∑ W : Finset (Torus d L), f.heavyLaw W * uPenW W = uPen := by
      cases U with
      | finite u =>
        dsimp only [uPenW, uPen]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun W _ => by ring
      | infinite =>
        dsimp only [uPenW, uPen]
        simp
    rw [hu_eq]
    ring
  rw [havg_lhs] at havg
  unfold freeEnergyFunc
  have hT_sh : T * shannonEnt f.heavyLaw ≤ T * Real.log 2 * N := by
    have := mul_le_mul_of_nonneg_left hsh (le_of_lt hT); linarith
  linarith

/-- **Lemma 2.3 (Free gas in a set).** Given `MatrixEntropyInput d`, `d ≥ 2`, `L ≥ 3`, `T > 0`,
    `μ : ℝ`, `B ⊆ Λ`, `φ : Λ → [0, 1]`, for `γ_B = 1_B γ 1_B`,
    `Tr((h - μ) φ γ_B φ) - T Tr(φ s(γ_B) φ) ≤ -p_L ∑_{x∈B} φ(x)^2 + |∇φ|_1^2 + ∑_{x∈B,y∉B,x~y} φ(x)^2`. -/
theorem lemma_2_3 (d : ℕ) (hd : 2 ≤ d) (hEnt : MatrixEntropyInput d)
    (L : ℕ) [NeZero L] (hL : 3 ≤ L) (T : ℝ) (hT : 0 < T) (μ : ℝ)
    (B : Finset (Torus d L)) (φ : Torus d L → ℝ)
    (hφ : ∀ x : Torus d L, φ x ∈ Set.Icc (0 : ℝ) 1) :
    let γB := projMatrix B * freeGasDM d L T μ * projMatrix B
    ((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) *
        (diagReal φ * γB * diagReal φ)).trace.re -
      T * ((diagReal φ * opBinEnt γB * diagReal φ).trace).re ≤
    -freePressureL d L T μ * (∑ x ∈ B, (φ x) ^ 2) +
      torusGradSq φ +
      ∑ x ∈ B, ∑ y : Torus d L, if y ∉ B ∧ torusAdj x y then (φ x) ^ 2 else 0 := by
  intro γB
  set γ := freeGasDM d L T μ
  obtain ⟨hγ_dm, hγ_diag⟩ := freeGasDM_diag_identity hL T hT μ
  have hcomp := hEnt.opBinEnt_compress L hL B γ hγ_dm
  have hcomp_conj : (diagReal φ * (opBinEnt γB - projMatrix B * opBinEnt γ * projMatrix B) *
      (diagReal φ)ᴴ).PosSemidef := hcomp.mul_mul_conjTranspose_same (diagReal φ)
  rw [(diagReal_isHermitian φ).eq] at hcomp_conj
  have hent_le : ∑ x ∈ B, (φ x) ^ 2 * (opBinEnt γ x x).re ≤
      ((diagReal φ * opBinEnt γB * diagReal φ).trace).re := by
    have htr_nonneg : 0 ≤ ((diagReal φ * (opBinEnt γB - projMatrix B * opBinEnt γ * projMatrix B) *
        diagReal φ).trace).re := by
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      exact Finset.sum_nonneg fun x _ => posSemidef_diag_re_nonneg hcomp_conj x
    have htr_split : ((diagReal φ * (opBinEnt γB - projMatrix B * opBinEnt γ * projMatrix B) *
        diagReal φ).trace).re =
        ((diagReal φ * opBinEnt γB * diagReal φ).trace).re -
          ((diagReal φ * (projMatrix B * opBinEnt γ * projMatrix B) * diagReal φ).trace).re := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    have htr_proj : ((diagReal φ * (projMatrix B * opBinEnt γ * projMatrix B) * diagReal φ).trace).re =
        ∑ x ∈ B, (φ x) ^ 2 * (opBinEnt γ x x).re := by
      simp only [Matrix.trace, Matrix.diag_apply, diagReal, projMatrix, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Complex.re_sum]
      rw [← Finset.sum_subset (Finset.subset_univ B)]
      · refine Finset.sum_congr rfl fun x hx => ?_
        simp only [hx, ↓reduceIte, one_mul, mul_one, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        ring
      · intro x _ hx
        simp [hx]
    linarith
  have hdiag_sum :
      ∑ x ∈ B, (φ x) ^ 2 *
        (((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) * γ -
          (T : ℂ) • opBinEnt γ) x x).re =
      -freePressureL d L T μ * ∑ x ∈ B, (φ x) ^ 2 := by
    calc ∑ x ∈ B, (φ x) ^ 2 *
          (((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) * γ -
            (T : ℂ) • opBinEnt γ) x x).re
        = ∑ x ∈ B, (φ x) ^ 2 * (-freePressureL d L T μ) :=
          Finset.sum_congr rfl fun x _ => by rw [hγ_diag x]
      _ = -freePressureL d L T μ * ∑ x ∈ B, (φ x) ^ 2 := by
          rw [← Finset.sum_mul, mul_comm]
  have hdiag_expand :
      ∑ x ∈ B, (φ x) ^ 2 *
        (((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) * γ -
          (T : ℂ) • opBinEnt γ) x x).re =
      (∑ x ∈ B, ∑ y : Torus d L, (if torusAdj x y then -((φ x) ^ 2 * (γ y x).re) else 0)) -
        μ * (∑ x ∈ B, (φ x) ^ 2 * (γ x x).re) -
        T * (∑ x ∈ B, (φ x) ^ 2 * (opBinEnt γ x x).re) := by
    have hpt : ∀ x : Torus d L,
        (((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) * γ -
          (T : ℂ) • opBinEnt γ) x x).re =
        (∑ y : Torus d L, (if torusAdj x y then -(γ y x).re else 0)) -
          μ * (γ x x).re - T * (opBinEnt γ x x).re := by
      intro x
      simp only [Matrix.sub_apply, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_re, Complex.re_sum,
        hoppingMatrix, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      congr 2
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    simp_rw [hpt, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      · refine Finset.sum_congr rfl fun x _ => by ring
    · refine Finset.sum_congr rfl fun x _ => by ring
  have htr_lhs :
      ((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) *
        (diagReal φ * γB * diagReal φ)).trace.re =
      (∑ x ∈ B, ∑ y ∈ B, (if torusAdj x y then -(φ x * φ y * (γ y x).re) else 0)) -
        μ * (∑ x ∈ B, (φ x) ^ 2 * (γ x x).re) := by
    set M : Matrix (Torus d L) (Torus d L) ℂ := diagReal φ * γB * diagReal φ
    have hM : ∀ y x : Torus d L,
        M y x = (if y ∈ B ∧ x ∈ B then (φ y : ℂ) * γ y x * (φ x : ℂ) else 0) := by
      intro y x
      dsimp only [M, γB, γ]
      simp only [diagReal, projMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hy : y ∈ B <;> by_cases hx : x ∈ B <;> simp [hy, hx, mul_assoc]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    congr 1
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, hoppingMatrix]
      have hterm : ∀ x y : Torus d L,
          ((if torusAdj x y then (-1 : ℂ) else 0) * M y x).re =
          if x ∈ B ∧ y ∈ B ∧ torusAdj x y then -(φ x * φ y * (γ y x).re) else 0 := by
        intro x y
        rw [hM y x]
        by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> by_cases ha : torusAdj x y
        · simp only [hx, hy, ha, and_self, ↓reduceIte, neg_mul, one_mul, Complex.neg_re,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
          ring
        all_goals simp [hx, hy, ha]
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hterm x y]
      rw [← Finset.sum_subset (Finset.subset_univ B)]
      · refine Finset.sum_congr rfl fun x hx => ?_
        rw [← Finset.sum_subset (Finset.subset_univ B)]
        · refine Finset.sum_congr rfl fun y hy => ?_
          simp [hx, hy]
        · intro y _ hy; simp [hy]
      · intro x _ hx
        refine Finset.sum_eq_zero fun y _ => ?_
        simp [hx]
    · congr 1
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      have hterm : ∀ x : Torus d L,
          (M x x).re = if x ∈ B then (φ x) ^ 2 * (γ x x).re else 0 := by
        intro x
        rw [hM x x]
        by_cases hx : x ∈ B
        · simp only [hx, and_self, ↓reduceIte, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
          ring
        · simp [hx]
      rw [Finset.sum_congr rfl fun x _ => hterm x]
      rw [← Finset.sum_subset (Finset.subset_univ B)]
      · refine Finset.sum_congr rfl fun x hx => by simp [hx]
      · intro x _ hx; simp [hx]
  have hhop_diff :
      (∑ x ∈ B, ∑ y ∈ B, (if torusAdj x y then -(φ x * φ y * (γ y x).re) else 0)) -
        (∑ x ∈ B, ∑ y : Torus d L, (if torusAdj x y then -((φ x) ^ 2 * (γ y x).re) else 0)) ≤
      torusGradSq φ +
        ∑ x ∈ B, ∑ y : Torus d L, (if y ∉ B ∧ torusAdj x y then (φ x) ^ 2 else 0) := by
    have hsplit : ∀ x ∈ B,
        (∑ y : Torus d L, (if torusAdj x y then -((φ x) ^ 2 * (γ y x).re) else 0)) =
        (∑ y ∈ B, (if torusAdj x y then -((φ x) ^ 2 * (γ y x).re) else 0)) +
          (∑ y : Torus d L, (if y ∉ B ∧ torusAdj x y then -((φ x) ^ 2 * (γ y x).re) else 0)) := by
      intro x _
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => y ∈ B)]
      congr 1
      · have : Finset.univ.filter (fun y : Torus d L => y ∈ B) = B := by ext y; simp
        rw [this]
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y ∈ B <;> by_cases ha : torusAdj x y <;> simp [hy, ha]
    have hsum_split :
        (∑ x ∈ B, ∑ y : Torus d L, (if torusAdj x y then -((φ x) ^ 2 * (γ y x).re) else 0)) =
        (∑ x ∈ B, ∑ y ∈ B, (if torusAdj x y then -((φ x) ^ 2 * (γ y x).re) else 0)) +
          (∑ x ∈ B, ∑ y : Torus d L, (if y ∉ B ∧ torusAdj x y then -((φ x) ^ 2 * (γ y x).re) else 0)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hsplit
    rw [hsum_split]
    have hsymm :
        (∑ x ∈ B, ∑ y ∈ B, (if torusAdj x y then -((φ x) ^ 2 * (γ y x).re) else 0)) =
        (∑ x ∈ B, ∑ y ∈ B, (if torusAdj x y then -((φ y) ^ 2 * (γ y x).re) else 0)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hre : (γ x y).re = (γ y x).re := by
        have := congr_arg Complex.re (congr_fun (congr_fun hγ_dm.1.isHermitian y) x)
        simpa [Matrix.conjTranspose_apply] using this
      by_cases ha : torusAdj y x
      · have ha' := torusAdj_symm ha
        simp [ha, ha', hre]
      · have ha' : ¬ torusAdj x y := fun h => ha (torusAdj_symm h)
        simp [ha, ha']
    have hBB :
        (∑ x ∈ B, ∑ y ∈ B, (if torusAdj x y then -(φ x * φ y * (γ y x).re) else 0)) -
          (∑ x ∈ B, ∑ y ∈ B, (if torusAdj x y then -((φ x) ^ 2 * (γ y x).re) else 0)) ≤
        torusGradSq φ := by
      have havg :
          (∑ x ∈ B, ∑ y ∈ B, (if torusAdj x y then -(φ x * φ y * (γ y x).re) else 0)) -
            (∑ x ∈ B, ∑ y ∈ B, (if torusAdj x y then -((φ x) ^ 2 * (γ y x).re) else 0)) =
          (1 / 2 : ℝ) * ∑ x ∈ B, ∑ y ∈ B,
            (if torusAdj x y then (φ x - φ y) ^ 2 * (γ y x).re else 0) := by
        have h2 : 2 * ((∑ x ∈ B, ∑ y ∈ B, (if torusAdj x y then -(φ x * φ y * (γ y x).re) else 0)) -
              (∑ x ∈ B, ∑ y ∈ B, (if torusAdj x y then -((φ x) ^ 2 * (γ y x).re) else 0))) =
            ∑ x ∈ B, ∑ y ∈ B, (if torusAdj x y then (φ x - φ y) ^ 2 * (γ y x).re else 0) := by
          have hsub :
              2 * ((∑ x ∈ B, ∑ y ∈ B, (if torusAdj x y then -(φ x * φ y * (γ y x).re) else 0)) -
                (∑ x ∈ B, ∑ y ∈ B, (if torusAdj x y then -((φ x) ^ 2 * (γ y x).re) else 0))) =
              2 * (∑ x ∈ B, ∑ y ∈ B, (if torusAdj x y then -(φ x * φ y * (γ y x).re) else 0)) -
                (∑ x ∈ B, ∑ y ∈ B, (if torusAdj x y then -((φ x) ^ 2 * (γ y x).re) else 0)) -
                (∑ x ∈ B, ∑ y ∈ B, (if torusAdj x y then -((φ y) ^ 2 * (γ y x).re) else 0)) := by
            linarith [hsymm]
          rw [hsub, Finset.mul_sum]
          simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> ring
        linarith
      rw [havg]
      unfold torusGradSq
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ x ∈ B, ∑ y ∈ B, (if torusAdj x y then (φ x - φ y) ^ 2 * (γ y x).re else 0)
          ≤ ∑ x ∈ B, ∑ y ∈ B, (if torusAdj x y then (φ x - φ y) ^ 2 else 0) := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
            split_ifs
            · have hb := (abs_le.mp (isOneParticleDM_re_abs_le_one hγ_dm x y)).2
              nlinarith [sq_nonneg (φ x - φ y)]
            · exact le_rfl
        _ ≤ ∑ x : Torus d L, ∑ y : Torus d L, (if torusAdj x y then (φ x - φ y) ^ 2 else 0) := by
            refine (Finset.sum_le_sum fun x _ =>
              Finset.sum_le_univ_sum_of_nonneg (fun y => by split_ifs <;> positivity)).trans ?_
            exact Finset.sum_le_univ_sum_of_nonneg fun x =>
              Finset.sum_nonneg fun y _ => by split_ifs <;> positivity
    have hBext :
        -(∑ x ∈ B, ∑ y : Torus d L, (if y ∉ B ∧ torusAdj x y then -((φ x) ^ 2 * (γ y x).re) else 0)) ≤
        ∑ x ∈ B, ∑ y : Torus d L, (if y ∉ B ∧ torusAdj x y then (φ x) ^ 2 else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      split_ifs
      · have hb := (abs_le.mp (isOneParticleDM_re_abs_le_one hγ_dm x y)).2
        nlinarith [sq_nonneg (φ x)]
      · simp
    linarith
  have hT_ent : T * (∑ x ∈ B, (φ x) ^ 2 * (opBinEnt γ x x).re) ≤
      T * ((diagReal φ * opBinEnt γB * diagReal φ).trace).re :=
    mul_le_mul_of_nonneg_left hent_le (le_of_lt hT)
  linarith

private lemma exists_admissible_fermi_minimizer {d L : ℕ} [NeZero L]
    (U : Repulsion) (T : ℝ) (hT : 0 < T) (μ : ℝ) :
    ∃ dmStar : Finset (Torus d L) → Matrix (Torus d L) (Torus d L) ℂ,
      (∀ W, AdmissibleDM U W (dmStar W)) ∧
      (∀ W, elecEnergy U μ W (dmStar W) - T * trBinEnt (dmStar W) =
        -T * fermionLogZ d L U T μ W) := by
  let dmStar : Finset (Torus d L) → Matrix (Torus d L) (Torus d L) ℂ := fun W =>
    match U with
    | .finite u =>
        cfc (fun e : ℝ => (1 + Real.exp ((e - μ) / T))⁻¹)
          (hoppingMatrix d L + (u : ℂ) • projMatrix W)
    | .infinite =>
        extendByZero W (cfc (fun e : ℝ => (1 + Real.exp ((e - μ) / T))⁻¹)
          (restrictedHopping d L W))
  refine ⟨dmStar, ?_, ?_⟩
  · intro W
    cases U with
    | finite u =>
      have hm := matrix_fermi_minimizer (hopping_plus_proj_isHermitian d L u W) hT μ
      exact ⟨hm.1, fun h => by cases h⟩
    | infinite =>
      have hH := restrictedHopping_isHermitian d L W
      have hm := matrix_fermi_minimizer hH hT μ
      set GΩ := cfc (fun e : ℝ => (1 + Real.exp ((e - μ) / T))⁻¹) (restrictedHopping d L W)
      have hGeq_fn : ∀ v : Torus d L → ℂ,
          star v ⬝ᵥ (extendByZero W GΩ).mulVec v =
            star (fun a : {x : Torus d L // x ∉ W} => v a.1) ⬝ᵥ
              GΩ.mulVec (fun a : {x : Torus d L // x ∉ W} => v a.1) := by
        intro v
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, extendByZero]
        rw [sum_compl_eq_subtype W
          (fun x => star (v x) * ∑ y, (if hx : x ∉ W then if hy : y ∉ W then GΩ ⟨x, hx⟩ ⟨y, hy⟩ else 0 else 0) * v y)
          (fun x hx => by
            have h0 : ∑ y : Torus d L,
                (if hx0 : x ∉ W then if hy0 : y ∉ W then GΩ ⟨x, hx0⟩ ⟨y, hy0⟩ else 0 else 0) * v y = 0 :=
              Finset.sum_eq_zero fun y _ => by simp [hx]
            rw [h0, mul_zero])]
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        rw [sum_compl_eq_subtype W
          (fun y => (if hx : a.1 ∉ W then if hy : y ∉ W then GΩ ⟨a.1, hx⟩ ⟨y, hy⟩ else 0 else 0) * v y)
          (fun y hy => by simp [a.2, hy])]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp [a.2, b.2]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun v => ?_⟩
        · ext x y
          simp only [dmStar, extendByZero, Matrix.conjTranspose_apply]
          by_cases hx : x ∉ W <;> by_cases hy : y ∉ W
          · simp only [hx, hy, ↓reduceDIte]
            have h := congr_fun (congr_fun hm.1.1.isHermitian ⟨x, hx⟩) ⟨y, hy⟩
            simpa [Matrix.conjTranspose_apply] using h
          · simp [hx, hy]
          · simp [hx, hy]
          · simp [hx, hy]
        · have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hm.1.1).2 (fun a => v a.1)
          change 0 ≤ star v ⬝ᵥ (extendByZero W GΩ).mulVec v
          rw [hGeq_fn v]
          exact hq
      · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun v => ?_⟩
        · ext x y
          simp only [dmStar, Matrix.sub_apply, Matrix.one_apply, extendByZero,
            Matrix.conjTranspose_apply, star_sub]
          by_cases hx : x ∉ W <;> by_cases hy : y ∉ W
          · simp only [hx, hy, ↓reduceDIte]
            have h := congr_fun (congr_fun hm.1.1.isHermitian ⟨x, hx⟩) ⟨y, hy⟩
            by_cases hxy : x = y
            · subst hxy; simpa [Matrix.conjTranspose_apply] using h
            · have hyx : y ≠ x := Ne.symm hxy
              simpa [Matrix.conjTranspose_apply, hxy, hyx] using h
          · have hne : x ≠ y := fun h => hy (h ▸ hx)
            have hne' : y ≠ x := Ne.symm hne
            simp [hx, hy, hne, hne']
          · have hne : x ≠ y := fun h => hx (h.symm ▸ hy)
            have hne' : y ≠ x := Ne.symm hne
            simp [hx, hy, hne, hne']
          · by_cases hxy : x = y
            · subst hxy; simp [hx]
            · have hyx : y ≠ x := Ne.symm hxy
              simp [hx, hy, hxy, hyx]
        · let vΩ : {x : Torus d L // x ∉ W} → ℂ := fun a => v a.1
          have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hm.1.2).2 vΩ
          have hdecomp : star v ⬝ᵥ (1 - extendByZero W GΩ).mulVec v =
              star vΩ ⬝ᵥ (1 - GΩ).mulVec vΩ + ∑ x ∈ W, star (v x) * v x := by
            have h1 : star v ⬝ᵥ (1 - extendByZero W GΩ).mulVec v =
                (∑ x : Torus d L, star (v x) * v x) - star v ⬝ᵥ (extendByZero W GΩ).mulVec v := by
              rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]; rfl
            have h2 : star vΩ ⬝ᵥ (1 - GΩ).mulVec vΩ =
                (∑ x : {x : Torus d L // x ∉ W}, star (vΩ x) * vΩ x) - star vΩ ⬝ᵥ GΩ.mulVec vΩ := by
              rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]; rfl
            have hsum_split : (∑ x : Torus d L, star (v x) * v x) =
                (∑ x : {x : Torus d L // x ∉ W}, star (vΩ x) * vΩ x) + ∑ x ∈ W, star (v x) * v x := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Torus d L => x ∉ W)]
              congr 1
              · exact Finset.sum_subtype (Finset.univ.filter (fun z : Torus d L => z ∉ W))
                  (fun z => by simp) (fun z => star (v z) * v z)
              · have hW : Finset.univ.filter (fun x : Torus d L => ¬ x ∉ W) = W := by ext x; simp
                rw [hW]
            rw [h1, h2, hsum_split, hGeq_fn v]; ring
          have hW_nonneg : 0 ≤ ∑ x ∈ W, star (v x) * v x :=
            Finset.sum_nonneg fun x _ => star_mul_self_nonneg (v x)
          change 0 ≤ star v ⬝ᵥ (1 - extendByZero W GΩ).mulVec v
          rw [hdecomp]
          exact add_nonneg hq hW_nonneg
      · intro _ x hx y
        simp [dmStar, extendByZero, hx]
  · intro W
    cases U with
    | finite u =>
      have hm := matrix_fermi_minimizer (hopping_plus_proj_isHermitian d L u W) hT μ
      have hen : ((hoppingMatrix d L + (u : ℂ) • projMatrix W -
          (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) * dmStar W).trace.re =
          elecEnergy (.finite u) μ W (dmStar W) := by
        unfold elecEnergy
        have hsplit : hoppingMatrix d L + (u : ℂ) • projMatrix W -
            (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ) =
            (hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) +
            (u : ℂ) • projMatrix W := by abel
        rw [hsplit, Matrix.add_mul, Matrix.trace_add, Complex.add_re, Matrix.smul_mul,
          Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        congr 2
        simp only [Matrix.trace, Matrix.diag_apply, projMatrix, Matrix.diagonal_mul, Complex.re_sum]
        rw [← Finset.sum_subset (Finset.subset_univ W)]
        · refine Finset.sum_congr rfl fun x hx => by simp [hx]
        · intro x _ hx; simp [hx]
      rw [fermionLogZ, ← hen]
      exact hm.2
    | infinite =>
      have hH := restrictedHopping_isHermitian d L W
      have hm := matrix_fermi_minimizer hH hT μ
      set GΩ := cfc (fun e : ℝ => (1 + Real.exp ((e - μ) / T))⁻¹) (restrictedHopping d L W)
      have hent : trBinEnt (dmStar W) = trBinEnt GΩ :=
        trBinEnt_extendByZero W hm.1.1.isHermitian
      have hen : elecEnergy .infinite μ W (dmStar W) =
          ((restrictedHopping d L W - (μ : ℂ) • (1 : Matrix _ _ ℂ)) * GΩ).trace.re := by
        unfold elecEnergy
        rw [add_zero]
        simp only [dmStar, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Complex.re_sum, restrictedHopping]
        rw [sum_compl_eq_subtype W
          (fun x => ∑ y, ((hoppingMatrix d L x y - (μ : ℂ) * if x = y then 1 else 0) *
            extendByZero W GΩ y x).re)
          (fun x hx => Finset.sum_eq_zero fun y _ => by
            by_cases hy : y ∉ W <;> simp [extendByZero, hx, hy])]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sum_compl_eq_subtype W
          (fun y => ((hoppingMatrix d L a.1 y - (μ : ℂ) * if a.1 = y then 1 else 0) *
            extendByZero W GΩ y a.1).re)
          (fun y hy => by simp [extendByZero, hy])]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp [extendByZero, a.2, b.2, Subtype.ext_iff]
      rw [fermionLogZ, hent, hen]
      exact hm.2

private lemma exists_restricted_minimizer {d L : ℕ} [NeZero L]
    (U : Repulsion) (T : ℝ) (hT : 0 < T) (μ μh : ℝ)
    (pen : ℝ → ℝ) (hpen_cont : Continuous pen) :
    ∃ f0 : State d L U,
      ∀ f : State d L U,
        (freeEnergyFunc d L U T μ μh f0 + pen (heavyDensityFinite f0)) / ((L ^ d : ℕ) : ℝ) ≤
        (freeEnergyFunc d L U T μ μh f + pen (heavyDensityFinite f)) / ((L ^ d : ℕ) : ℝ) := by
  obtain ⟨dmStar, hdm_adm, hdm_eq⟩ := exists_admissible_fermi_minimizer (d := d) (L := L) U T hT μ
  have hN_pos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos L) d)
  let Δ : Set (Finset (Torus d L) → ℝ) :=
    {P | (∀ W, 0 ≤ P W) ∧ ∑ W : Finset (Torus d L), P W = 1}
  have hΔ_nonempty : Δ.Nonempty := by
    refine ⟨fun W => if W = ∅ then 1 else 0, fun W => by dsimp; split_ifs <;> norm_num, ?_⟩
    simp
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed {P : Finset (Torus d L) → ℝ | ∀ W, 0 ≤ P W} := by
      have : {P : Finset (Torus d L) → ℝ | ∀ W, 0 ≤ P W} =
          ⋂ W : Finset (Torus d L), {P | 0 ≤ P W} := by ext P; simp
      rw [this]
      exact isClosed_iInter fun W => isClosed_le continuous_const (continuous_apply W)
    have h2 : IsClosed {P : Finset (Torus d L) → ℝ | ∑ W : Finset (Torus d L), P W = 1} :=
      isClosed_eq (continuous_finset_sum _ fun W _ => continuous_apply W) continuous_const
    exact h1.inter h2
  have hΔ_bdd : Bornology.IsBounded Δ := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Finset (Torus d L) → ℝ)]
    refine ⟨1, fun P hP => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro W
    rw [Real.norm_eq_abs, abs_of_nonneg (hP.1 W)]
    calc P W ≤ ∑ W' : Finset (Torus d L), P W' :=
          Finset.single_le_sum (fun W' _ => hP.1 W') (Finset.mem_univ W)
      _ = 1 := hP.2
  have hΔ_compact : IsCompact Δ := Metric.isCompact_of_isClosed_isBounded hΔ_closed hΔ_bdd
  let obj : (Finset (Torus d L) → ℝ) → ℝ := fun P =>
    ((∑ W : Finset (Torus d L), P W * (-T * fermionLogZ d L U T μ W - μh * (W.card : ℝ))) -
      T * shannonEnt P +
      pen ((∑ W : Finset (Torus d L), P W * (W.card : ℝ)) / ((L ^ d : ℕ) : ℝ))) /
      ((L ^ d : ℕ) : ℝ)
  have hobj_cont : Continuous obj := by
    unfold obj shannonEnt
    refine Continuous.div_const ?_ _
    refine Continuous.add (Continuous.sub ?_ ?_) ?_
    · exact continuous_finset_sum _ fun W _ => (continuous_apply W).mul continuous_const
    · refine continuous_const.mul (Continuous.neg ?_)
      exact continuous_finset_sum _ fun W _ => Real.continuous_mul_log.comp (continuous_apply W)
    · exact hpen_cont.comp (Continuous.div_const
        (continuous_finset_sum _ fun W _ => (continuous_apply W).mul continuous_const) _)
  obtain ⟨P0, hP0_mem, hP0_min⟩ := hΔ_compact.exists_isMinOn hΔ_nonempty hobj_cont.continuousOn
  let f0 : State d L U := ⟨P0, hP0_mem.1, hP0_mem.2, dmStar, hdm_adm⟩
  refine ⟨f0, fun f => ?_⟩
  have hf0_eq : (freeEnergyFunc d L U T μ μh f0 + pen (heavyDensityFinite f0)) / ((L ^ d : ℕ) : ℝ) =
      obj P0 := by
    unfold freeEnergyFunc obj heavyDensityFinite f0
    dsimp only
    simp_rw [hdm_eq]
  have hf_ge : obj f.heavyLaw ≤
      (freeEnergyFunc d L U T μ μh f + pen (heavyDensityFinite f)) / ((L ^ d : ℕ) : ℝ) := by
    unfold freeEnergyFunc obj heavyDensityFinite
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hN_pos)
    have hsum_le :
        ∑ W : Finset (Torus d L), f.heavyLaw W * (-T * fermionLogZ d L U T μ W - μh * (W.card : ℝ)) ≤
        ∑ W : Finset (Torus d L), f.heavyLaw W *
          (elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) - μh * (W.card : ℝ)) := by
      refine Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left ?_ (f.heavyLaw_nonneg W)
      have hv := single_W_fermi_variational U T hT μ W (f.dm W) (f.dm_admissible W)
      linarith
    linarith
  exact le_trans (le_of_eq hf0_eq) (le_trans (hP0_min ⟨f.heavyLaw_nonneg, f.heavyLaw_sum⟩) hf_ge)

private lemma heavyDensityFinite_bounds {d L : ℕ} [NeZero L] {U : Repulsion} (f : State d L U) :
    0 ≤ heavyDensityFinite f ∧ heavyDensityFinite f ≤ 1 := by
  have hN_pos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos L) d)
  have hcard : ∀ W : Finset (Torus d L), (W.card : ℝ) ≤ ((L ^ d : ℕ) : ℝ) := by
    intro W
    have h1 : W.card ≤ Fintype.card (Torus d L) := Finset.card_le_univ W
    have h2 : Fintype.card (Torus d L) = L ^ d := by simp [Fintype.card_pi, ZMod.card]
    rw [h2] at h1
    exact_mod_cast h1
  unfold heavyDensityFinite
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun W _ => mul_nonneg (f.heavyLaw_nonneg W) (Nat.cast_nonneg _))
      (le_of_lt hN_pos)
  · rw [div_le_one hN_pos]
    calc ∑ W : Finset (Torus d L), f.heavyLaw W * (W.card : ℝ)
        ≤ ∑ W : Finset (Torus d L), f.heavyLaw W * ((L ^ d : ℕ) : ℝ) :=
          Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left (hcard W) (f.heavyLaw_nonneg W)
      _ = ((L ^ d : ℕ) : ℝ) := by rw [← Finset.sum_mul, f.heavyLaw_sum, one_mul]

set_option maxHeartbeats 1200000 in
/-- **Lemma 3.1 (Point of coexistence).** For `d ≥ 2`, compact `K ⊆ (-2d, 2d)`, there exists
    `C > 0` depending only on `d, K` such that for `0 < b ≤ 1/16`, `s ≥ 1`, `0 < η ≤ b/(4s)`,
    there exists `L₀ ≥ 3` such that for `μ ∈ K`, `U ≥ C`, `0 < T ≤ η/8`, `L ≥ L₀`, there exists
    `μ_L` with `|μ_L - p_0(μ)| ≤ η`, `φ_e(μ_L) = φ_h(μ_L) = φ`, `-p_0 - 4η ≤ φ ≤ min(-p_L, -μ_L)`,
    minimizers `Φ_e, Φ_h` exist, and every minimizer satisfies eq. (3.7). -/
theorem lemma_3_1 (d : ℕ) (hd : 2 ≤ d) (K : Set ℝ) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (b : ℝ), 0 < b → b ≤ 1 / 16 → ∀ (s : ℕ), 1 ≤ s →
        ∀ (η : ℝ), 0 < η → η ≤ b / (4 * (s : ℝ)) →
          ∃ L₀ : ℕ, 3 ≤ L₀ ∧
            ∀ μ ∈ K, ∀ U : Repulsion, U.ge C →
              ∀ (T : ℝ), 0 < T → T ≤ η / 8 →
                ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
                  ∃ μL : ℝ,
                    |μL - freePressureZero d μ| ≤ η ∧
                    phiE d L U T μ μL b s = phiH d L U T μ μL b s ∧
                    -freePressureZero d μ - 4 * η ≤ phiE d L U T μ μL b s ∧
                    phiE d L U T μ μL b s ≤ min (-freePressureL d L T μ) (-μL) ∧
                    (∃ Φe : State d L U,
                      restrictedFe d L U T μ μL b s Φe / ((L ^ d : ℕ) : ℝ) =
                        phiE d L U T μ μL b s) ∧
                    (∃ Φh : State d L U,
                      restrictedFh d L U T μ μL b s Φh / ((L ^ d : ℕ) : ℝ) =
                        phiH d L U T μ μL b s) ∧
                    (∀ Φe : State d L U,
                      restrictedFe d L U T μ μL b s Φe / ((L ^ d : ℕ) : ℝ) =
                        phiE d L U T μ μL b s →
                      heavyDensityFinite Φe ≤ 4 * b + C * (s : ℝ) * η ∧
                      (∑ W : Finset (Torus d L), Φe.heavyLaw W * (bdryCard W : ℝ)) ≤
                        C * η * ((L ^ d : ℕ) : ℝ) ∧
                      (match U with
                       | .finite u =>
                           (∑ W : Finset (Torus d L), Φe.heavyLaw W *
                             ∑ x ∈ W, (Φe.dm W x x).re) ≤ (C * η / u) * ((L ^ d : ℕ) : ℝ)
                       | .infinite =>
                           (∑ W : Finset (Torus d L), Φe.heavyLaw W *
                             ∑ x ∈ W, (Φe.dm W x x).re) = 0)) ∧
                    (∀ Φh : State d L U,
                      restrictedFh d L U T μ μL b s Φh / ((L ^ d : ℕ) : ℝ) =
                        phiH d L U T μ μL b s →
                      1 - 4 * b - C * (s : ℝ) * η ≤ heavyDensityFinite Φh ∧
                      (∑ W : Finset (Torus d L), Φh.heavyLaw W * (bdryCard W : ℝ)) ≤
                        C * η * ((L ^ d : ℕ) : ℝ) ∧
                      (match U with
                       | .finite u =>
                           (∑ W : Finset (Torus d L), Φh.heavyLaw W *
                             ∑ x ∈ W, (Φh.dm W x x).re) ≤ (C * η / u) * ((L ^ d : ℕ) : ℝ)
                       | .infinite =>
                           (∑ W : Finset (Torus d L), Φh.heavyLaw W *
                             ∑ x ∈ W, (Φh.dm W x x).re) = 0)) := by
  obtain ⟨c_star, U_ap, C_ap, hc_star, hU_ap, hC_ap, hap⟩ :=
    apriori_freeEnergy_lower d hd K hK_comp hK_sub
  let C : ℝ := max (max U_ap 8) (8 / c_star)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8)
    (le_trans (le_max_right _ _) (le_max_left _ _))
  refine ⟨C, hC_pos, ?_⟩
  intro b hb hb16 s hs η hη hη_le
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hriem := freePressureL_bounds d hd K hK_comp hK_sub (η / 20) (by positivity)
  rw [Filter.eventually_atTop] at hriem
  obtain ⟨L1, hL1⟩ := hriem
  obtain ⟨L2, hL2⟩ := exists_nat_gt (20 * C_ap / η)
  refine ⟨max (max 3 L1) L2, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro μ hμ U hU T hT hTη L _ hL_ge
  have hL3 : 3 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_ge
  have hL1_le : L1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL_ge
  have hL2_le : L2 ≤ L := le_trans (le_max_right _ _) hL_ge
  have hU_ap' : U.ge U_ap := by
    cases U with
    | finite u => exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hU
    | infinite => trivial
  have hN_pos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos L) d)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCap_err : C_ap * ((L ^ (d - 1) : ℕ) : ℝ) / ((L ^ d : ℕ) : ℝ) ≤ η / 20 := by
    have hpow : ((L ^ d : ℕ) : ℝ) = ((L ^ (d - 1) : ℕ) : ℝ) * (L : ℝ) := by
      have : L ^ d = L ^ (d - 1) * L := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      exact_mod_cast this
    have hLd1_pos : (0 : ℝ) < ((L ^ (d - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (by omega) _)
    rw [hpow, mul_comm C_ap, mul_div_mul_left _ _ (ne_of_gt hLd1_pos)]
    have hLgt : 20 * C_ap / η < (L : ℝ) := lt_of_lt_of_le hL2 (Nat.cast_le.mpr hL2_le)
    rw [div_le_iff₀ hL_pos]
    have := (div_lt_iff₀ hη).mp hLgt
    linarith
  have hpL_lo : freePressureZero d μ - η / 20 ≤ freePressureL d L T μ := by
    have h := (hL1 L hL1_le hL3 μ hμ T hT).1
    have hI : neZeroOfThreeLe hL3 = ‹NeZero L› := Subsingleton.elim _ _
    rwa [hI] at h
  have hlog2 : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have h2Tlog : 2 * T * Real.log 2 ≤ 7 * η / 40 := by
    have : 2 * T * Real.log 2 ≤ 2 * (η / 8) * (7 / 10) := by
      have h1 : 2 * T ≤ 2 * (η / 8) := by linarith
      have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith
    linarith
  -- Upper bounds: phiE μh ≤ -p_L and phiH μh ≤ -μh, and existence of minimizers for any μh
  have hmin_e : ∀ μh : ℝ, ∃ Φe : State d L U,
      restrictedFe d L U T μ μh b s Φe / ((L ^ d : ℕ) : ℝ) = phiE d L U T μ μh b s := by
    intro μh
    have hpen_cont : Continuous (fun g : ℝ => (((L ^ d : ℕ) : ℝ) / (s : ℝ)) * max 0 (g - 3 * b)) :=
      continuous_const.mul (continuous_const.max (continuous_id.sub continuous_const))
    obtain ⟨f0, hf0⟩ := exists_restricted_minimizer (d := d) (L := L) U T hT μ μh _ hpen_cont
    refine ⟨f0, le_antisymm ?_ ?_⟩
    · refine le_csInf ⟨_, ⟨f0, rfl⟩⟩ ?_
      rintro _ ⟨f, rfl⟩
      exact hf0 f
    · exact csInf_le ⟨_, by rintro _ ⟨f, rfl⟩; exact hf0 f⟩ ⟨f0, rfl⟩
  have hmin_h : ∀ μh : ℝ, ∃ Φh : State d L U,
      restrictedFh d L U T μ μh b s Φh / ((L ^ d : ℕ) : ℝ) = phiH d L U T μ μh b s := by
    intro μh
    have hpen_cont : Continuous (fun g : ℝ => (((L ^ d : ℕ) : ℝ) / (s : ℝ)) * max 0 (1 - 3 * b - g)) :=
      continuous_const.mul (continuous_const.max (continuous_const.sub continuous_id))
    obtain ⟨f0, hf0⟩ := exists_restricted_minimizer (d := d) (L := L) U T hT μ μh _ hpen_cont
    refine ⟨f0, le_antisymm ?_ ?_⟩
    · refine le_csInf ⟨_, ⟨f0, rfl⟩⟩ ?_
      rintro _ ⟨f, rfl⟩
      exact hf0 f
    · exact csInf_le ⟨_, by rintro _ ⟨f, rfl⟩; exact hf0 f⟩ ⟨f0, rfl⟩
  have hphiE_le_state : ∀ (μh : ℝ) (f : State d L U),
      phiE d L U T μ μh b s ≤ restrictedFe d L U T μ μh b s f / ((L ^ d : ℕ) : ℝ) := by
    intro μh f
    obtain ⟨f0, hf0⟩ := hmin_e μh
    refine csInf_le ⟨phiE d L U T μ μh b s, ?_⟩ ⟨f, rfl⟩
    rintro _ ⟨f', rfl⟩
    have hbdd : BddBelow {v : ℝ | ∃ g : State d L U, v = restrictedFe d L U T μ μh b s g / ((L ^ d : ℕ) : ℝ)} := by
      have hpen_cont : Continuous (fun g : ℝ => (((L ^ d : ℕ) : ℝ) / (s : ℝ)) * max 0 (g - 3 * b)) :=
        continuous_const.mul (continuous_const.max (continuous_id.sub continuous_const))
      obtain ⟨f1, hf1⟩ := exists_restricted_minimizer (d := d) (L := L) U T hT μ μh _ hpen_cont
      exact ⟨_, by rintro _ ⟨g, rfl⟩; exact hf1 g⟩
    exact csInf_le hbdd ⟨f', rfl⟩
  have hphiH_le_state : ∀ (μh : ℝ) (f : State d L U),
      phiH d L U T μ μh b s ≤ restrictedFh d L U T μ μh b s f / ((L ^ d : ℕ) : ℝ) := by
    intro μh f
    have hpen_cont : Continuous (fun g : ℝ => (((L ^ d : ℕ) : ℝ) / (s : ℝ)) * max 0 (1 - 3 * b - g)) :=
      continuous_const.mul (continuous_const.max (continuous_const.sub continuous_id))
    obtain ⟨f1, hf1⟩ := exists_restricted_minimizer (d := d) (L := L) U T hT μ μh _ hpen_cont
    exact csInf_le ⟨_, by rintro _ ⟨g, rfl⟩; exact hf1 g⟩ ⟨f, rfl⟩
  -- Test state f_e (W = ∅, dm = freeGasDM) and f_h (W = univ, dm = 0)
  have hphiE_upper : ∀ μh : ℝ, phiE d L U T μ μh b s ≤ -freePressureL d L T μ := by
    intro μh
    obtain ⟨hγ_dm, hγ_diag⟩ := freeGasDM_diag_identity hL3 T hT μ
    have hzero_adm : ∀ W : Finset (Torus d L), AdmissibleDM U W (0 : Matrix (Torus d L) (Torus d L) ℂ) := by
      intro W
      refine ⟨⟨Matrix.PosSemidef.zero, ?_⟩, fun _ _ _ _ => rfl⟩
      rw [sub_zero]; exact Matrix.PosSemidef.one
    let fe : State d L U :=
      { heavyLaw := fun W => if W = ∅ then 1 else 0
        heavyLaw_nonneg := fun W => by split_ifs <;> norm_num
        heavyLaw_sum := by simp
        dm := fun W => if W = ∅ then freeGasDM d L T μ else 0
        dm_admissible := fun W => by
          by_cases hW : W = ∅
          · subst hW; simp only [↓reduceIte]; exact ⟨hγ_dm, fun _ x hx => by simp at hx⟩
          · simp only [hW, ↓reduceIte]; exact hzero_adm W }
    have hg0 : heavyDensityFinite fe = 0 := by
      unfold heavyDensityFinite fe; simp
    have hsh0 : shannonEnt fe.heavyLaw = 0 := by
      unfold shannonEnt fe
      rw [Finset.sum_eq_single (∅ : Finset (Torus d L))]
      · simp
      · intro W _ hW; simp [hW]
      · intro h; exact absurd (Finset.mem_univ _) h
    have helec_fe : elecEnergy U μ ∅ (freeGasDM d L T μ) - T * trBinEnt (freeGasDM d L T μ) =
        -freePressureL d L T μ * ((L ^ d : ℕ) : ℝ) := by
      have he_eq : elecEnergy U μ ∅ (freeGasDM d L T μ) =
          ((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) *
            freeGasDM d L T μ).trace.re := by
        unfold elecEnergy; cases U <;> simp
      rw [he_eq]
      unfold trBinEnt
      have htr : ((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) *
          freeGasDM d L T μ).trace.re - T * (opBinEnt (freeGasDM d L T μ)).trace.re =
          ∑ x : Torus d L,
            (((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) *
              freeGasDM d L T μ - (T : ℂ) • opBinEnt (freeGasDM d L T μ)) x x).re := by
        simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [htr]
      simp_rw [hγ_diag]
      simp [Fintype.card_pi, ZMod.card, mul_comm]
    have hfe_val : restrictedFe d L U T μ μh b s fe / ((L ^ d : ℕ) : ℝ) = -freePressureL d L T μ := by
      unfold restrictedFe freeEnergyFunc
      rw [hg0, hsh0, show max 0 (0 - 3 * b) = 0 from max_eq_left (by linarith)]
      have hsum : ∑ W : Finset (Torus d L), fe.heavyLaw W *
          (elecEnergy U μ W (fe.dm W) - T * trBinEnt (fe.dm W) - μh * (W.card : ℝ)) =
          -freePressureL d L T μ * ((L ^ d : ℕ) : ℝ) := by
        rw [Finset.sum_eq_single (∅ : Finset (Torus d L))]
        · dsimp only [fe]; simp [helec_fe]
        · intro W _ hW; dsimp only [fe]; simp [hW]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      field_simp [ne_of_gt hN_pos]
      ring
    rw [← hfe_val]
    exact hphiE_le_state μh fe
  have hphiH_upper : ∀ μh : ℝ, phiH d L U T μ μh b s ≤ -μh := by
    intro μh
    have hzero_adm : ∀ W : Finset (Torus d L), AdmissibleDM U W (0 : Matrix (Torus d L) (Torus d L) ℂ) := by
      intro W
      refine ⟨⟨Matrix.PosSemidef.zero, ?_⟩, fun _ _ _ _ => rfl⟩
      rw [sub_zero]; exact Matrix.PosSemidef.one
    let fh : State d L U :=
      { heavyLaw := fun W => if W = Finset.univ then 1 else 0
        heavyLaw_nonneg := fun W => by split_ifs <;> norm_num
        heavyLaw_sum := by simp
        dm := fun _ => 0
        dm_admissible := hzero_adm }
    have hg1 : heavyDensityFinite fh = 1 := by
      unfold heavyDensityFinite fh
      rw [Finset.sum_eq_single (Finset.univ : Finset (Torus d L))]
      · simp [Fintype.card_pi, ZMod.card, div_self (ne_of_gt hN_pos)]
      · intro W _ hW; simp [hW]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsh0 : shannonEnt fh.heavyLaw = 0 := by
      unfold shannonEnt fh
      rw [Finset.sum_eq_single (Finset.univ : Finset (Torus d L))]
      · simp
      · intro W _ hW; simp [hW]
      · intro h; exact absurd (Finset.mem_univ _) h
    have htr0 : trBinEnt (0 : Matrix (Torus d L) (Torus d L) ℂ) = 0 := by
      have h0 := trBinEnt_le_sum_diag (M := (0 : Matrix (Torus d L) (Torus d L) ℂ))
        ⟨Matrix.PosSemidef.zero, by rw [sub_zero]; exact Matrix.PosSemidef.one⟩
      have h0' : (0 : Matrix (Torus d L) (Torus d L) ℂ) =
          (1 : Matrix (Torus d L) (Torus d L) ℂ) * Matrix.diagonal (fun _ => ((0 : ℝ) : ℂ)) *
            (1 : Matrix (Torus d L) (Torus d L) ℂ)ᴴ := by simp
      unfold trBinEnt opBinEnt
      rw [cfc_eq_unitary_diagonal Matrix.isHermitian_zero (fun _ => (0 : ℝ))
        (by simp) (by simp) h0' binEnt, trace_unitary_diagonal_re 1 (by simp)]
      simp [binEnt_zero]
    have hfh_val : restrictedFh d L U T μ μh b s fh / ((L ^ d : ℕ) : ℝ) = -μh := by
      unfold restrictedFh freeEnergyFunc
      rw [hg1, hsh0, show max 0 (1 - 3 * b - 1) = 0 from max_eq_left (by linarith)]
      have hsum : ∑ W : Finset (Torus d L), fh.heavyLaw W *
          (elecEnergy U μ W (fh.dm W) - T * trBinEnt (fh.dm W) - μh * (W.card : ℝ)) =
          -μh * ((L ^ d : ℕ) : ℝ) := by
        rw [Finset.sum_eq_single (Finset.univ : Finset (Torus d L))]
        · dsimp only [fh]
          have he0 : elecEnergy U μ Finset.univ (0 : Matrix (Torus d L) (Torus d L) ℂ) = 0 := by
            unfold elecEnergy; cases U <;> simp
          rw [if_pos rfl, one_mul, he0, htr0]
          simp [Fintype.card_pi, ZMod.card]
        · intro W _ hW; dsimp only [fh]; simp [hW]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      field_simp [ne_of_gt hN_pos]
      ring
    rw [← hfh_val]
    exact hphiH_le_state μh fh
  -- Per-site a priori lower bound for any state f and any μh
  let uPenSite : State d L U → ℝ := fun f =>
    match U with
    | .finite u =>
        (u / 2) * ((∑ W : Finset (Torus d L), f.heavyLaw W *
          ∑ x ∈ W, (f.dm W x x).re) / ((L ^ d : ℕ) : ℝ))
    | .infinite => 0
  have hap_site : ∀ (μh : ℝ) (f : State d L U),
      -freePressureZero d μ * (1 - heavyDensityFinite f) - μh * heavyDensityFinite f +
        (1 / 2 : ℝ) * c_star *
          ((∑ W : Finset (Torus d L), f.heavyLaw W * (bdryCard W : ℝ)) / ((L ^ d : ℕ) : ℝ)) +
        uPenSite f - 9 * η / 40 ≤
      freeEnergyFunc d L U T μ μh f / ((L ^ d : ℕ) : ℝ) := by
    intro μh f
    have h1 := hap μ hμ μh U hU_ap' T hT L hL3 f
    have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hN_pos)
    have hNne : ((L ^ d : ℕ) : ℝ) ≠ 0 := ne_of_gt hN_pos
    cases U with
    | finite u =>
      dsimp only [uPenSite] at hdiv ⊢
      have hsim :
          (-freePressureZero d μ * (1 - heavyDensityFinite f) * ((L ^ d : ℕ) : ℝ) -
            μh * heavyDensityFinite f * ((L ^ d : ℕ) : ℝ) +
            (1 / 2 : ℝ) * c_star * (∑ W : Finset (Torus d L), f.heavyLaw W * (bdryCard W : ℝ)) +
            (u / 2) * (∑ W : Finset (Torus d L), f.heavyLaw W * ∑ x ∈ W, (f.dm W x x).re) -
            2 * T * Real.log 2 * ((L ^ d : ℕ) : ℝ) - C_ap * ((L ^ (d - 1) : ℕ) : ℝ)) /
            ((L ^ d : ℕ) : ℝ) =
          -freePressureZero d μ * (1 - heavyDensityFinite f) - μh * heavyDensityFinite f +
            (1 / 2 : ℝ) * c_star *
              ((∑ W : Finset (Torus d L), f.heavyLaw W * (bdryCard W : ℝ)) / ((L ^ d : ℕ) : ℝ)) +
            (u / 2) * ((∑ W : Finset (Torus d L), f.heavyLaw W *
              ∑ x ∈ W, (f.dm W x x).re) / ((L ^ d : ℕ) : ℝ)) -
            2 * T * Real.log 2 - C_ap * ((L ^ (d - 1) : ℕ) : ℝ) / ((L ^ d : ℕ) : ℝ) := by
        field_simp [hNne]
      rw [hsim] at hdiv
      linarith
    | infinite =>
      dsimp only [uPenSite] at hdiv ⊢
      have hsim :
          (-freePressureZero d μ * (1 - heavyDensityFinite f) * ((L ^ d : ℕ) : ℝ) -
            μh * heavyDensityFinite f * ((L ^ d : ℕ) : ℝ) +
            (1 / 2 : ℝ) * c_star * (∑ W : Finset (Torus d L), f.heavyLaw W * (bdryCard W : ℝ)) +
            0 -
            2 * T * Real.log 2 * ((L ^ d : ℕ) : ℝ) - C_ap * ((L ^ (d - 1) : ℕ) : ℝ)) /
            ((L ^ d : ℕ) : ℝ) =
          -freePressureZero d μ * (1 - heavyDensityFinite f) - μh * heavyDensityFinite f +
            (1 / 2 : ℝ) * c_star *
              ((∑ W : Finset (Torus d L), f.heavyLaw W * (bdryCard W : ℝ)) / ((L ^ d : ℕ) : ℝ)) +
            0 -
            2 * T * Real.log 2 - C_ap * ((L ^ (d - 1) : ℕ) : ℝ) / ((L ^ d : ℕ) : ℝ) := by
        field_simp [hNne]; ring
      rw [hsim] at hdiv
      linarith
  have hpen_nonneg_terms : ∀ f : State d L U,
      0 ≤ (1 / 2 : ℝ) * c_star *
        ((∑ W : Finset (Torus d L), f.heavyLaw W * (bdryCard W : ℝ)) / ((L ^ d : ℕ) : ℝ)) ∧
      0 ≤ uPenSite f := by
    intro f
    constructor
    · exact mul_nonneg (by positivity) (div_nonneg
        (Finset.sum_nonneg fun W _ => mul_nonneg (f.heavyLaw_nonneg W) (Nat.cast_nonneg _))
        (le_of_lt hN_pos))
    · dsimp only [uPenSite]
      cases U with
      | finite u =>
        have hu_pos : 0 < u := lt_of_lt_of_le hC_pos hU
        exact mul_nonneg (by positivity) (div_nonneg
          (Finset.sum_nonneg fun W _ => mul_nonneg (f.heavyLaw_nonneg W)
            (Finset.sum_nonneg fun x _ => (isOneParticleDM_diag_bounds (f.dm_admissible W).1 x).1))
          (le_of_lt hN_pos))
      | infinite => exact le_rfl
  -- Endpoint inequalities at p₀ - η and p₀ + η
  have hleft : phiE d L U T μ (freePressureZero d μ - η) b s ≤
      phiH d L U T μ (freePressureZero d μ - η) b s := by
    obtain ⟨Φh, hΦh⟩ := hmin_h (freePressureZero d μ - η)
    have h1 := hap_site (freePressureZero d μ - η) Φh
    have h2 := hpen_nonneg_terms Φh
    have hg := heavyDensityFinite_bounds Φh
    have hFh_eq : restrictedFh d L U T μ (freePressureZero d μ - η) b s Φh / ((L ^ d : ℕ) : ℝ) =
        freeEnergyFunc d L U T μ (freePressureZero d μ - η) Φh / ((L ^ d : ℕ) : ℝ) +
          (1 / (s : ℝ)) * max 0 (1 - 3 * b - heavyDensityFinite Φh) := by
      unfold restrictedFh
      field_simp [ne_of_gt hN_pos, ne_of_gt hs_pos]
    have hlow : -freePressureZero d μ + 11 * η / 40 ≤
        phiH d L U T μ (freePressureZero d μ - η) b s := by
      rw [← hΦh, hFh_eq]
      by_cases hgh : 1 / 2 ≤ heavyDensityFinite Φh
      · have hm0 : 0 ≤ (1 / (s : ℝ)) * max 0 (1 - 3 * b - heavyDensityFinite Φh) :=
          mul_nonneg (by positivity) (le_max_left _ _)
        nlinarith
      · push_neg at hgh
        have hgap : 5 / 16 ≤ 1 - 3 * b - heavyDensityFinite Φh := by linarith
        have h1s : 4 * η / b ≤ 1 / (s : ℝ) := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (s : ℝ))).mp hη_le
          rw [div_le_div_iff₀ hb hs_pos]; linarith
        have h1s' : 64 * η ≤ 1 / (s : ℝ) := by
          have : 64 * η ≤ 4 * η / b := by rw [le_div_iff₀ hb]; nlinarith
          linarith
        have hpen : 20 * η ≤ (1 / (s : ℝ)) * max 0 (1 - 3 * b - heavyDensityFinite Φh) := by
          have hm : 5 / 16 ≤ max 0 (1 - 3 * b - heavyDensityFinite Φh) :=
            le_trans hgap (le_max_right _ _)
          nlinarith
        nlinarith
    have hup := hphiE_upper (freePressureZero d μ - η)
    linarith
  have hright : phiH d L U T μ (freePressureZero d μ + η) b s ≤
      phiE d L U T μ (freePressureZero d μ + η) b s := by
    obtain ⟨Φe, hΦe⟩ := hmin_e (freePressureZero d μ + η)
    have h1 := hap_site (freePressureZero d μ + η) Φe
    have h2 := hpen_nonneg_terms Φe
    have hg := heavyDensityFinite_bounds Φe
    have hFe_eq : restrictedFe d L U T μ (freePressureZero d μ + η) b s Φe / ((L ^ d : ℕ) : ℝ) =
        freeEnergyFunc d L U T μ (freePressureZero d μ + η) Φe / ((L ^ d : ℕ) : ℝ) +
          (1 / (s : ℝ)) * max 0 (heavyDensityFinite Φe - 3 * b) := by
      unfold restrictedFe
      field_simp [ne_of_gt hN_pos, ne_of_gt hs_pos]
    have hlow : -freePressureZero d μ - 29 * η / 40 ≤
        phiE d L U T μ (freePressureZero d μ + η) b s := by
      rw [← hΦe, hFe_eq]
      by_cases hgh : heavyDensityFinite Φe ≤ 1 / 2
      · have hm0 : 0 ≤ (1 / (s : ℝ)) * max 0 (heavyDensityFinite Φe - 3 * b) :=
          mul_nonneg (by positivity) (le_max_left _ _)
        nlinarith
      · push_neg at hgh
        have hgap : 5 / 16 ≤ heavyDensityFinite Φe - 3 * b := by linarith
        have h1s : 4 * η / b ≤ 1 / (s : ℝ) := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (s : ℝ))).mp hη_le
          rw [div_le_div_iff₀ hb hs_pos]; linarith
        have h1s' : 64 * η ≤ 1 / (s : ℝ) := by
          have : 64 * η ≤ 4 * η / b := by rw [le_div_iff₀ hb]; nlinarith
          linarith
        have hpen : 20 * η ≤ (1 / (s : ℝ)) * max 0 (heavyDensityFinite Φe - 3 * b) := by
          have hm : 5 / 16 ≤ max 0 (heavyDensityFinite Φe - 3 * b) :=
            le_trans hgap (le_max_right _ _)
          nlinarith
        nlinarith
    have hup := hphiH_upper (freePressureZero d μ + η)
    linarith
  -- Continuity of phiE and phiH (1-Lipschitz in μh)
  have hdiff_F : ∀ (μ₁ μ₂ : ℝ) (f : State d L U),
      freeEnergyFunc d L U T μ μ₁ f / ((L ^ d : ℕ) : ℝ) -
        freeEnergyFunc d L U T μ μ₂ f / ((L ^ d : ℕ) : ℝ) =
      (μ₂ - μ₁) * heavyDensityFinite f := by
    intro μ₁ μ₂ f
    unfold freeEnergyFunc heavyDensityFinite
    have hsum : (∑ W : Finset (Torus d L), f.heavyLaw W *
        (elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) - μ₁ * (W.card : ℝ))) -
        (∑ W : Finset (Torus d L), f.heavyLaw W *
        (elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) - μ₂ * (W.card : ℝ))) =
        (μ₂ - μ₁) * ∑ W : Finset (Torus d L), f.heavyLaw W * (W.card : ℝ) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun W _ => by ring
    have hNne : ((L ^ d : ℕ) : ℝ) ≠ 0 := ne_of_gt hN_pos
    field_simp [hNne]
    linarith
  have hphiE_cont : Continuous (fun μh : ℝ => phiE d L U T μ μh b s) := by
    rw [Metric.continuous_iff]
    intro μ₁ ε hε
    refine ⟨ε, hε, fun μ₂ hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    obtain ⟨f1, hf1⟩ := hmin_e μ₁
    obtain ⟨f2, hf2⟩ := hmin_e μ₂
    have h12 : phiE d L U T μ μ₂ b s - phiE d L U T μ μ₁ b s ≤ |μ₂ - μ₁| := by
      have hle := hphiE_le_state μ₂ f1
      have hsub : restrictedFe d L U T μ μ₂ b s f1 / ((L ^ d : ℕ) : ℝ) -
          restrictedFe d L U T μ μ₁ b s f1 / ((L ^ d : ℕ) : ℝ) =
          (μ₁ - μ₂) * heavyDensityFinite f1 := by
        unfold restrictedFe
        have := hdiff_F μ₂ μ₁ f1
        linarith [add_div (freeEnergyFunc d L U T μ μ₂ f1)
          ((((L ^ d : ℕ) : ℝ) / (s : ℝ)) * max 0 (heavyDensityFinite f1 - 3 * b)) ((L ^ d : ℕ) : ℝ),
          add_div (freeEnergyFunc d L U T μ μ₁ f1)
          ((((L ^ d : ℕ) : ℝ) / (s : ℝ)) * max 0 (heavyDensityFinite f1 - 3 * b)) ((L ^ d : ℕ) : ℝ)]
      have hg := heavyDensityFinite_bounds f1
      have habs : (μ₁ - μ₂) * heavyDensityFinite f1 ≤ |μ₂ - μ₁| := by
        have h1 : μ₁ - μ₂ ≤ |μ₂ - μ₁| := by rw [abs_sub_comm]; exact le_abs_self _
        calc (μ₁ - μ₂) * heavyDensityFinite f1 ≤ |μ₂ - μ₁| * heavyDensityFinite f1 :=
              mul_le_mul_of_nonneg_right h1 hg.1
          _ ≤ |μ₂ - μ₁| * 1 := mul_le_mul_of_nonneg_left hg.2 (abs_nonneg _)
          _ = |μ₂ - μ₁| := mul_one _
      linarith
    have h21 : phiE d L U T μ μ₁ b s - phiE d L U T μ μ₂ b s ≤ |μ₂ - μ₁| := by
      have hle := hphiE_le_state μ₁ f2
      have hsub : restrictedFe d L U T μ μ₁ b s f2 / ((L ^ d : ℕ) : ℝ) -
          restrictedFe d L U T μ μ₂ b s f2 / ((L ^ d : ℕ) : ℝ) =
          (μ₂ - μ₁) * heavyDensityFinite f2 := by
        unfold restrictedFe
        have := hdiff_F μ₁ μ₂ f2
        linarith [add_div (freeEnergyFunc d L U T μ μ₁ f2)
          ((((L ^ d : ℕ) : ℝ) / (s : ℝ)) * max 0 (heavyDensityFinite f2 - 3 * b)) ((L ^ d : ℕ) : ℝ),
          add_div (freeEnergyFunc d L U T μ μ₂ f2)
          ((((L ^ d : ℕ) : ℝ) / (s : ℝ)) * max 0 (heavyDensityFinite f2 - 3 * b)) ((L ^ d : ℕ) : ℝ)]
      have hg := heavyDensityFinite_bounds f2
      have habs : (μ₂ - μ₁) * heavyDensityFinite f2 ≤ |μ₂ - μ₁| := by
        have := le_abs_self (μ₂ - μ₁); nlinarith
      linarith
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hphiH_cont : Continuous (fun μh : ℝ => phiH d L U T μ μh b s) := by
    rw [Metric.continuous_iff]
    intro μ₁ ε hε
    refine ⟨ε, hε, fun μ₂ hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    obtain ⟨f1, hf1⟩ := hmin_h μ₁
    obtain ⟨f2, hf2⟩ := hmin_h μ₂
    have h12 : phiH d L U T μ μ₂ b s - phiH d L U T μ μ₁ b s ≤ |μ₂ - μ₁| := by
      have hle := hphiH_le_state μ₂ f1
      have hsub : restrictedFh d L U T μ μ₂ b s f1 / ((L ^ d : ℕ) : ℝ) -
          restrictedFh d L U T μ μ₁ b s f1 / ((L ^ d : ℕ) : ℝ) =
          (μ₁ - μ₂) * heavyDensityFinite f1 := by
        unfold restrictedFh
        have := hdiff_F μ₂ μ₁ f1
        linarith [add_div (freeEnergyFunc d L U T μ μ₂ f1)
          ((((L ^ d : ℕ) : ℝ) / (s : ℝ)) * max 0 (1 - 3 * b - heavyDensityFinite f1)) ((L ^ d : ℕ) : ℝ),
          add_div (freeEnergyFunc d L U T μ μ₁ f1)
          ((((L ^ d : ℕ) : ℝ) / (s : ℝ)) * max 0 (1 - 3 * b - heavyDensityFinite f1)) ((L ^ d : ℕ) : ℝ)]
      have hg := heavyDensityFinite_bounds f1
      have habs : (μ₁ - μ₂) * heavyDensityFinite f1 ≤ |μ₂ - μ₁| := by
        have h1 : μ₁ - μ₂ ≤ |μ₂ - μ₁| := by rw [abs_sub_comm]; exact le_abs_self _
        calc (μ₁ - μ₂) * heavyDensityFinite f1 ≤ |μ₂ - μ₁| * heavyDensityFinite f1 :=
              mul_le_mul_of_nonneg_right h1 hg.1
          _ ≤ |μ₂ - μ₁| * 1 := mul_le_mul_of_nonneg_left hg.2 (abs_nonneg _)
          _ = |μ₂ - μ₁| := mul_one _
      linarith
    have h21 : phiH d L U T μ μ₁ b s - phiH d L U T μ μ₂ b s ≤ |μ₂ - μ₁| := by
      have hle := hphiH_le_state μ₁ f2
      have hsub : restrictedFh d L U T μ μ₁ b s f2 / ((L ^ d : ℕ) : ℝ) -
          restrictedFh d L U T μ μ₂ b s f2 / ((L ^ d : ℕ) : ℝ) =
          (μ₂ - μ₁) * heavyDensityFinite f2 := by
        unfold restrictedFh
        have := hdiff_F μ₁ μ₂ f2
        linarith [add_div (freeEnergyFunc d L U T μ μ₁ f2)
          ((((L ^ d : ℕ) : ℝ) / (s : ℝ)) * max 0 (1 - 3 * b - heavyDensityFinite f2)) ((L ^ d : ℕ) : ℝ),
          add_div (freeEnergyFunc d L U T μ μ₂ f2)
          ((((L ^ d : ℕ) : ℝ) / (s : ℝ)) * max 0 (1 - 3 * b - heavyDensityFinite f2)) ((L ^ d : ℕ) : ℝ)]
      have hg := heavyDensityFinite_bounds f2
      have habs : (μ₂ - μ₁) * heavyDensityFinite f2 ≤ |μ₂ - μ₁| := by
        have := le_abs_self (μ₂ - μ₁); nlinarith
      linarith
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  -- IVT on [p₀ - η, p₀ + η]
  let g_ivt : ℝ → ℝ := fun μh => phiE d L U T μ μh b s - phiH d L U T μ μh b s
  have hIcc : (0 : ℝ) ∈ Set.Icc (g_ivt (freePressureZero d μ - η)) (g_ivt (freePressureZero d μ + η)) :=
    ⟨by dsimp [g_ivt]; linarith, by dsimp [g_ivt]; linarith⟩
  have hivt := intermediate_value_Icc (by linarith : freePressureZero d μ - η ≤ freePressureZero d μ + η)
    (hphiE_cont.sub hphiH_cont).continuousOn hIcc
  obtain ⟨μL, hμL_mem, hμL_zero⟩ := hivt
  have hμL_abs : |μL - freePressureZero d μ| ≤ η := abs_le.mpr ⟨by linarith [hμL_mem.1], by linarith [hμL_mem.2]⟩
  have hphi_eq : phiE d L U T μ μL b s = phiH d L U T μ μL b s := sub_eq_zero.mp hμL_zero
  have hphi_upper : phiE d L U T μ μL b s ≤ min (-freePressureL d L T μ) (-μL) :=
    le_min (hphiE_upper μL) (hphi_eq.symm ▸ hphiH_upper μL)
  have hphi_lower : -freePressureZero d μ - 4 * η ≤ phiE d L U T μ μL b s := by
    obtain ⟨Φe, hΦe⟩ := hmin_e μL
    have h1 := hap_site μL Φe
    have h2 := hpen_nonneg_terms Φe
    have hg := heavyDensityFinite_bounds Φe
    have hFe_eq : restrictedFe d L U T μ μL b s Φe / ((L ^ d : ℕ) : ℝ) =
        freeEnergyFunc d L U T μ μL Φe / ((L ^ d : ℕ) : ℝ) +
          (1 / (s : ℝ)) * max 0 (heavyDensityFinite Φe - 3 * b) := by
      unfold restrictedFe; field_simp [ne_of_gt hN_pos, ne_of_gt hs_pos]
    have hm0 : 0 ≤ (1 / (s : ℝ)) * max 0 (heavyDensityFinite Φe - 3 * b) :=
      mul_nonneg (by positivity) (le_max_left _ _)
    rw [← hΦe, hFe_eq]
    have hμ_ge : -η ≤ freePressureZero d μ - μL := by linarith [hμL_mem.2]
    have hμg : -η ≤ (freePressureZero d μ - μL) * heavyDensityFinite Φe := by
      have h1 : -η * heavyDensityFinite Φe ≤ (freePressureZero d μ - μL) * heavyDensityFinite Φe :=
        mul_le_mul_of_nonneg_right hμ_ge hg.1
      have h2 : -η ≤ -η * heavyDensityFinite Φe := by nlinarith [hg.2, hη]
      linarith
    linarith [h1, h2.1, h2.2, hm0, hμg]
  refine ⟨μL, hμL_abs, hphi_eq, hphi_lower, hphi_upper, hmin_e μL, hmin_h μL, ?_, ?_⟩
  · intro Φe hΦe
    have h1 := hap_site μL Φe
    have h2 := hpen_nonneg_terms Φe
    have hg := heavyDensityFinite_bounds Φe
    have hFe_eq : restrictedFe d L U T μ μL b s Φe / ((L ^ d : ℕ) : ℝ) =
        freeEnergyFunc d L U T μ μL Φe / ((L ^ d : ℕ) : ℝ) +
          (1 / (s : ℝ)) * max 0 (heavyDensityFinite Φe - 3 * b) := by
      unfold restrictedFe; field_simp [ne_of_gt hN_pos, ne_of_gt hs_pos]
    have hup : restrictedFe d L U T μ μL b s Φe / ((L ^ d : ℕ) : ℝ) ≤ -freePressureZero d μ + η / 20 := by
      rw [hΦe]; linarith [hphiE_upper μL, hpL_lo]
    have hslack :
        (1 / 2 : ℝ) * c_star *
          ((∑ W : Finset (Torus d L), Φe.heavyLaw W * (bdryCard W : ℝ)) / ((L ^ d : ℕ) : ℝ)) +
        uPenSite Φe +
        (1 / (s : ℝ)) * max 0 (heavyDensityFinite Φe - 3 * b) ≤ 2 * η := by
      rw [hFe_eq] at hup
      have hμ_ge : -η ≤ freePressureZero d μ - μL := by linarith [hμL_mem.2]
      have hμg : -η ≤ (freePressureZero d μ - μL) * heavyDensityFinite Φe := by
        have ha : -η * heavyDensityFinite Φe ≤ (freePressureZero d μ - μL) * heavyDensityFinite Φe :=
          mul_le_mul_of_nonneg_right hμ_ge hg.1
        have hb' : -η ≤ -η * heavyDensityFinite Φe := by nlinarith [hg.2, hη]
        linarith
      linarith [h1, hup, hμg]
    have hm0 : 0 ≤ (1 / (s : ℝ)) * max 0 (heavyDensityFinite Φe - 3 * b) :=
      mul_nonneg (by positivity) (le_max_left _ _)
    have hC8 : 8 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
    have hCc : 8 / c_star ≤ C := le_max_right _ _
    refine ⟨?_, ?_, ?_⟩
    · have hpen_le : (1 / (s : ℝ)) * (heavyDensityFinite Φe - 3 * b) ≤ 2 * η := by
        have := mul_le_mul_of_nonneg_left (le_max_right 0 (heavyDensityFinite Φe - 3 * b))
          (by positivity : (0 : ℝ) ≤ 1 / (s : ℝ))
        linarith
      have hmul := mul_le_mul_of_nonneg_left hpen_le (le_of_lt hs_pos)
      rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hs_pos), one_mul] at hmul
      have hcs : 2 * (s : ℝ) * η ≤ C * (s : ℝ) * η := by
        have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ C) (le_of_lt (mul_pos hs_pos hη))
        linarith
      linarith
    · have hbd_le : (1 / 2 : ℝ) * c_star *
          ((∑ W : Finset (Torus d L), Φe.heavyLaw W * (bdryCard W : ℝ)) / ((L ^ d : ℕ) : ℝ)) ≤ 2 * η := by
        linarith
      have hbd_le2 : (∑ W : Finset (Torus d L), Φe.heavyLaw W * (bdryCard W : ℝ)) / ((L ^ d : ℕ) : ℝ) ≤
          4 * η / c_star := by
        rw [le_div_iff₀ hc_star]; linarith
      have h4c : 4 * η / c_star ≤ C * η := by
        have h1' := (div_le_iff₀ hc_star).mp hCc
        rw [div_le_iff₀ hc_star]
        have := mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) ≤ C * c_star) (le_of_lt hη)
        linarith
      have hle := le_trans hbd_le2 h4c
      rwa [div_le_iff₀ hN_pos] at hle
    · cases U with
      | finite u =>
        have hu_pos : 0 < u := lt_of_lt_of_le hC_pos hU
        have hu_le : (u / 2) * ((∑ W : Finset (Torus d L), Φe.heavyLaw W *
            ∑ x ∈ W, (Φe.dm W x x).re) / ((L ^ d : ℕ) : ℝ)) ≤ 2 * η := by
          dsimp only [uPenSite] at hslack; linarith
        have hu_le2 : (∑ W : Finset (Torus d L), Φe.heavyLaw W *
            ∑ x ∈ W, (Φe.dm W x x).re) / ((L ^ d : ℕ) : ℝ) ≤ C * η / u := by
          rw [le_div_iff₀ hu_pos]
          have h4C : 4 * η ≤ C * η := mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) ≤ C) (le_of_lt hη)
          linarith
        rwa [div_le_iff₀ hN_pos] at hu_le2
      | infinite =>
        refine Finset.sum_eq_zero fun W _ => ?_
        have h0 : ∑ x ∈ W, (Φe.dm W x x).re = 0 :=
          Finset.sum_eq_zero fun x hx => by rw [(Φe.dm_admissible W).2 rfl x hx x]; simp
        rw [h0, mul_zero]
  · intro Φh hΦh
    have h1 := hap_site μL Φh
    have h2 := hpen_nonneg_terms Φh
    have hg := heavyDensityFinite_bounds Φh
    have hFh_eq : restrictedFh d L U T μ μL b s Φh / ((L ^ d : ℕ) : ℝ) =
        freeEnergyFunc d L U T μ μL Φh / ((L ^ d : ℕ) : ℝ) +
          (1 / (s : ℝ)) * max 0 (1 - 3 * b - heavyDensityFinite Φh) := by
      unfold restrictedFh; field_simp [ne_of_gt hN_pos, ne_of_gt hs_pos]
    have hup : restrictedFh d L U T μ μL b s Φh / ((L ^ d : ℕ) : ℝ) ≤ -freePressureZero d μ + η / 20 := by
      rw [hΦh, ← hphi_eq]; linarith [hphiE_upper μL, hpL_lo]
    have hslack :
        (1 / 2 : ℝ) * c_star *
          ((∑ W : Finset (Torus d L), Φh.heavyLaw W * (bdryCard W : ℝ)) / ((L ^ d : ℕ) : ℝ)) +
        uPenSite Φh +
        (1 / (s : ℝ)) * max 0 (1 - 3 * b - heavyDensityFinite Φh) ≤ 2 * η := by
      rw [hFh_eq] at hup
      have hμ_ge : -η ≤ freePressureZero d μ - μL := by linarith [hμL_mem.2]
      have hμg : -η ≤ (freePressureZero d μ - μL) * heavyDensityFinite Φh := by
        have ha : -η * heavyDensityFinite Φh ≤ (freePressureZero d μ - μL) * heavyDensityFinite Φh :=
          mul_le_mul_of_nonneg_right hμ_ge hg.1
        have hb' : -η ≤ -η * heavyDensityFinite Φh := by nlinarith [hg.2, hη]
        linarith
      linarith [h1, hup, hμg]
    have hm0 : 0 ≤ (1 / (s : ℝ)) * max 0 (1 - 3 * b - heavyDensityFinite Φh) :=
      mul_nonneg (by positivity) (le_max_left _ _)
    have hC8 : 8 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
    have hCc : 8 / c_star ≤ C := le_max_right _ _
    refine ⟨?_, ?_, ?_⟩
    · have hpen_le : (1 / (s : ℝ)) * (1 - 3 * b - heavyDensityFinite Φh) ≤ 2 * η := by
        have := mul_le_mul_of_nonneg_left (le_max_right 0 (1 - 3 * b - heavyDensityFinite Φh))
          (by positivity : (0 : ℝ) ≤ 1 / (s : ℝ))
        linarith
      have hmul := mul_le_mul_of_nonneg_left hpen_le (le_of_lt hs_pos)
      rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hs_pos), one_mul] at hmul
      have hcs : 2 * (s : ℝ) * η ≤ C * (s : ℝ) * η := by
        have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ C) (le_of_lt (mul_pos hs_pos hη))
        linarith
      linarith
    · have hbd_le : (1 / 2 : ℝ) * c_star *
          ((∑ W : Finset (Torus d L), Φh.heavyLaw W * (bdryCard W : ℝ)) / ((L ^ d : ℕ) : ℝ)) ≤ 2 * η := by
        linarith
      have hbd_le2 : (∑ W : Finset (Torus d L), Φh.heavyLaw W * (bdryCard W : ℝ)) / ((L ^ d : ℕ) : ℝ) ≤
          4 * η / c_star := by
        rw [le_div_iff₀ hc_star]; linarith
      have h4c : 4 * η / c_star ≤ C * η := by
        have h1' := (div_le_iff₀ hc_star).mp hCc
        rw [div_le_iff₀ hc_star]
        have := mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) ≤ C * c_star) (le_of_lt hη)
        linarith
      have hle := le_trans hbd_le2 h4c
      rwa [div_le_iff₀ hN_pos] at hle
    · cases U with
      | finite u =>
        have hu_pos : 0 < u := lt_of_lt_of_le hC_pos hU
        have hu_le : (u / 2) * ((∑ W : Finset (Torus d L), Φh.heavyLaw W *
            ∑ x ∈ W, (Φh.dm W x x).re) / ((L ^ d : ℕ) : ℝ)) ≤ 2 * η := by
          dsimp only [uPenSite] at hslack; linarith
        have hu_le2 : (∑ W : Finset (Torus d L), Φh.heavyLaw W *
            ∑ x ∈ W, (Φh.dm W x x).re) / ((L ^ d : ℕ) : ℝ) ≤ C * η / u := by
          rw [le_div_iff₀ hu_pos]
          have h4C : 4 * η ≤ C * η := mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) ≤ C) (le_of_lt hη)
          linarith
        rwa [div_le_iff₀ hN_pos] at hu_le2
      | infinite =>
        refine Finset.sum_eq_zero fun W _ => ?_
        have h0 : ∑ x ∈ W, (Φh.dm W x x).re = 0 :=
          Finset.sum_eq_zero fun x hx => by rw [(Φh.dm_admissible W).2 rfl x hx x]; simp
        rw [h0, mul_zero]

end FalicovKimball
