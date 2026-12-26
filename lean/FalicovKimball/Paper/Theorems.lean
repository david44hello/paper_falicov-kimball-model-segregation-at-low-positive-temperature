/-
Copyright (C) the author 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: the author
-/
module

public import FalicovKimball.Defs.Witness
public import FalicovKimball.LeafAndPressure

/-!
# Track E: Main Theorems (Theorem 1.1, Corollary 1.2, Theorem 1.3(a),(b), Equation (1.3))

First establishes the universal infinite-volume variational lower bound (avoiding any forward
reference between Theorem 1.1 and Theorem 1.3(a)), then proves Theorem 1.1, Corollary 1.2,
Theorem 1.3(a) (including the ergodic dichotomy and explicit mixture decomposition),
Theorem 1.3(b), and Equation (1.3).
-/

@[expose] public section

namespace FalicovKimball

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

private theorem bdry_ratio_tendsto_zero {m : ℕ} (C_bdry : ℝ) :
    Filter.Tendsto
      (fun L : ℕ => C_bdry * ((L ^ m : ℕ) : ℝ) / ((L ^ (m + 1) : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
  have h1 : ∀ᶠ (L : ℕ) in Filter.atTop, (1 ≤ L) := Filter.eventually_atTop.mpr ⟨1, fun L h => h⟩
  have hEq : (fun L : ℕ => C_bdry * ((L ^ m : ℕ) : ℝ) / ((L ^ (m + 1) : ℕ) : ℝ)) =ᶠ[Filter.atTop]
      (fun L : ℕ => C_bdry * ((L : ℝ)⁻¹)) := by
    filter_upwards [h1] with L hL
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hL)
    have hLm0 : ((L ^ m : ℕ) : ℝ) ≠ 0 := by
      rw [Nat.cast_pow]
      exact pow_ne_zero m hL0
    push_cast
    rw [pow_succ]
    field_simp
  rw [Filter.tendsto_congr' hEq]
  simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C_bdry

private theorem universal_inf_variational_lower_pos {d : ℕ} (hd : 1 ≤ d)
    {U : Repulsion} {T : ℝ} (hT : 0 < T)
    (sys : InfiniteSystemInput d U T hT) (ω : sys.InfState) (μ μh : ℝ) :
    -pressure d U T μ μh ≤ freeEnergyDensity sys ω μ μh := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨C_bdry, h_bdry⟩ := sys.restrict_freeEnergy_le ω μ μh
  have h_ev : ∀ᶠ (L : ℕ) in Filter.atTop,
      -finitePressureNat (m + 1) L U T μ μh ≤
        freeEnergyDensity sys ω μ μh +
          C_bdry * ((L ^ m : ℕ) : ℝ) / ((L ^ (m + 1) : ℕ) : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 3] with L hL
    letI : NeZero L := neZeroOfThreeLe hL
    have hLpos : (0 : ℝ) < ((L ^ (m + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_pow]
      exact pow_pos (Nat.cast_pos.mpr (by omega)) (m + 1)
    have h1 := freeEnergyFunc_ge_neg_finitePressure hL U T hT μ μh (sys.restrictToTorus ω L hL)
    have h2 : freeEnergyFunc (m + 1) L U T μ μh (sys.restrictToTorus ω L hL) ≤
        ((L ^ (m + 1) : ℕ) : ℝ) * freeEnergyDensity sys ω μ μh +
          C_bdry * ((L ^ m : ℕ) : ℝ) := h_bdry L hL
    have h3 : -finitePressure (m + 1) L U T μ μh * ((L ^ (m + 1) : ℕ) : ℝ) ≤
        ((L ^ (m + 1) : ℕ) : ℝ) * freeEnergyDensity sys ω μ μh +
          C_bdry * ((L ^ m : ℕ) : ℝ) := le_trans h1 h2
    have h4 : -finitePressure (m + 1) L U T μ μh ≤
        freeEnergyDensity sys ω μ μh +
          C_bdry * ((L ^ m : ℕ) : ℝ) / ((L ^ (m + 1) : ℕ) : ℝ) := by
      rw [← le_div_iff₀ hLpos] at h3
      convert h3 using 1
      field_simp
    simpa [finitePressureNat, hL] using h4
  have h_lhs : Filter.Tendsto (fun L : ℕ => -finitePressureNat (m + 1) L U T μ μh)
      Filter.atTop (nhds (-pressure (m + 1) U T μ μh)) :=
    (sys.pressure_tendsto μ μh).neg
  have h_rhs : Filter.Tendsto
      (fun L : ℕ => freeEnergyDensity sys ω μ μh +
        C_bdry * ((L ^ m : ℕ) : ℝ) / ((L ^ (m + 1) : ℕ) : ℝ))
      Filter.atTop (nhds (freeEnergyDensity sys ω μ μh + 0)) :=
    tendsto_const_nhds.add (bdry_ratio_tendsto_zero C_bdry)
  simpa using le_of_tendsto_of_tendsto h_lhs h_rhs h_ev

private theorem infiniteSystemInput_zero_false {U : Repulsion} {T : ℝ} (hT : 0 < T)
    (sys : InfiniteSystemInput 0 U T hT) : False := by
  let C₀ : ℝ := canonicalFreeEnergy 0 U T 0 (1 / 2)
  have hfloor : ∀ n ∈ Set.Ioo (0 : ℝ) 1, ∀ L : ℕ,
      Nat.floor (n * ((L ^ 0 : ℕ) : ℝ)) = 0 := by
    intro n hn L
    simp only [pow_zero, Nat.cast_one, mul_one]
    exact Nat.floor_eq_zero.mpr hn.2
  have hcanNat_eq : ∀ n ∈ Set.Ioo (0 : ℝ) 1, ∀ L : ℕ,
      canonicalFreeEnergyNat 0 L U T 0 n = canonicalFreeEnergyNat 0 L U T 0 (1 / 2) := by
    intro n hn L
    have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    unfold canonicalFreeEnergyNat
    split_ifs with hL
    · unfold canonicalFreeEnergyL
      rw [hfloor n hn L, hfloor (1 / 2) hhalf L]
    · rfl
  have hcan_eq : ∀ n ∈ Set.Ioo (0 : ℝ) 1, canonicalFreeEnergy 0 U T 0 n = C₀ := by
    intro n hn
    dsimp [C₀, canonicalFreeEnergy]
    congr 1
    ext L
    exact hcanNat_eq n hn L
  have hP0 : pressure 0 U T 0 0 = -C₀ := by
    rw [sys.canonical_duality 0 0]
    have hset : {v : ℝ | ∃ n ∈ Set.Ioo (0 : ℝ) 1,
        v = 0 * n - canonicalFreeEnergy 0 U T 0 n} = {-C₀} := by
      ext v
      simp only [Set.mem_setOf_eq, zero_mul, zero_sub, Set.mem_singleton_iff]
      constructor
      · rintro ⟨n, hn, rfl⟩
        rw [hcan_eq n hn]
      · rintro rfl
        refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [hcan_eq (1 / 2) ⟨by norm_num, by norm_num⟩]
    rw [hset, csSup_singleton]
  have hP1 : pressure 0 U T 0 1 = 1 - C₀ := by
    rw [sys.canonical_duality 0 1]
    apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
    · refine ⟨1 / 2 - C₀, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [hcan_eq (1 / 2) ⟨by norm_num, by norm_num⟩]
      ring
    · rintro v ⟨n, hn, rfl⟩
      rw [hcan_eq n hn]
      linarith [hn.2]
    · intro w hw
      let n : ℝ := max (1 / 2) ((w + C₀ + 1) / 2)
      have hn_mem : n ∈ Set.Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
        exact max_lt (by norm_num) (by linarith)
      refine ⟨1 * n - canonicalFreeEnergy 0 U T 0 n, ⟨n, hn_mem, rfl⟩, ?_⟩
      rw [hcan_eq n hn_mem]
      have hle : (w + C₀ + 1) / 2 ≤ n := le_max_right _ _
      linarith
  let A : ℕ → ℝ := fun L =>
    if hL : 3 ≤ L then
      letI : NeZero L := neZeroOfThreeLe hL
      Real.exp (fermionLogZ 0 L U T 0 ∅)
    else 1
  let B : ℕ → ℝ := fun L =>
    if hL : 3 ≤ L then
      letI : NeZero L := neZeroOfThreeLe hL
      Real.exp (fermionLogZ 0 L U T 0 {Fin.elim0})
    else 0
  have h_ident : ∀ L : ℕ, 3 ≤ L →
      A L = Real.exp (-canonicalFreeEnergyNat 0 L U T 0 (1 / 2) / T) ∧
      A L + B L = Real.exp (finitePressureNat 0 L U T 0 0 / T) ∧
      finitePressureNat 0 L U T 0 1 = T * Real.log (A L + Real.exp (1 / T) * B L) := by
    intro L hL
    letI : NeZero L := neZeroOfThreeLe hL
    let x0 : Torus 0 L := Fin.elim0
    have hx0 : ∀ x : Torus 0 L, x = x0 := fun x => funext fun i => Fin.elim0 i
    have hW_cases : ∀ W : Finset (Torus 0 L), W = ∅ ∨ W = {x0} := by
      intro W
      by_cases hne : W.Nonempty
      · rcases hne with ⟨w, hw⟩
        right
        ext y
        rw [hx0 y, hx0 w] at *
        simp [hw]
      · left
        exact Finset.not_nonempty_iff_eq_empty.mp hne
    have huniv : (Finset.univ : Finset (Finset (Torus 0 L))) = {∅, {x0}} := by
      ext W
      simp [hW_cases W]
    have hne_pair : (∅ : Finset (Torus 0 L)) ≠ {x0} := by
      intro h
      have : x0 ∈ (∅ : Finset (Torus 0 L)) := h ▸ Finset.mem_singleton_self x0
      simp at this
    have hfilt : Finset.univ.filter (fun W : Finset (Torus 0 L) =>
        W.card = Nat.floor ((1 / 2 : ℝ) * ((L ^ 0 : ℕ) : ℝ))) = {∅} := by
      rw [hfloor (1 / 2) ⟨by norm_num, by norm_num⟩ L]
      ext W
      simp
    have hA_def : A L = Real.exp (fermionLogZ 0 L U T 0 ∅) := dif_pos hL
    have hB_def : B L = Real.exp (fermionLogZ 0 L U T 0 {x0}) := dif_pos hL
    have hT0 : T ≠ 0 := ne_of_gt hT
    refine ⟨?_, ?_, ?_⟩
    · rw [hA_def, canonicalFreeEnergyNat, dif_pos hL, canonicalFreeEnergyL, hfilt]
      simp only [pow_zero, Nat.cast_one, div_one, Finset.sum_singleton, Real.log_exp]
      congr 1
      field_simp
    · simp only [finitePressureNat, dif_pos hL, finitePressure, pow_zero, Nat.cast_one,
        div_one, zero_mul, zero_div, zero_add]
      have hsum : (∑ W : Finset (Torus 0 L), Real.exp (fermionLogZ 0 L U T 0 W)) = A L + B L := by
        rw [huniv, Finset.sum_pair hne_pair, hA_def, hB_def]
      rw [hsum]
      have hpos : 0 < A L + B L := by
        rw [hA_def, hB_def]
        positivity
      have hdiv : T * Real.log (A L + B L) / T = Real.log (A L + B L) := by field_simp
      rw [hdiv, Real.exp_log hpos]
    · simp only [finitePressureNat, dif_pos hL, finitePressure, pow_zero, Nat.cast_one, div_one]
      congr 2
      rw [huniv, Finset.sum_pair hne_pair]
      simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_div, zero_add,
        Finset.card_singleton, Nat.cast_one, mul_one]
      rw [Real.exp_add, hA_def, hB_def]
  have hA_lim : Filter.Tendsto A Filter.atTop (nhds (Real.exp (-C₀ / T))) := by
    have h1 := sys.canonical_tendsto 0 (1 / 2) ⟨by norm_num, by norm_num⟩
    have h2 : Filter.Tendsto
        (fun L => Real.exp (-canonicalFreeEnergyNat 0 L U T 0 (1 / 2) / T))
        Filter.atTop (nhds (Real.exp (-C₀ / T))) :=
      (Real.continuous_exp.tendsto _).comp (h1.neg.div_const T)
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with L hL
    exact (h_ident L hL).1.symm
  have hAB_lim : Filter.Tendsto (fun L => A L + B L) Filter.atTop (nhds (Real.exp (-C₀ / T))) := by
    have h1 := sys.pressure_tendsto 0 0
    rw [hP0] at h1
    have h2 : Filter.Tendsto
        (fun L => Real.exp (finitePressureNat 0 L U T 0 0 / T))
        Filter.atTop (nhds (Real.exp (-C₀ / T))) :=
      (Real.continuous_exp.tendsto _).comp (h1.div_const T)
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with L hL
    exact (h_ident L hL).2.1.symm
  have hB_lim : Filter.Tendsto B Filter.atTop (nhds 0) := by
    have hsub := hAB_lim.sub hA_lim
    simpa using hsub
  have hFP1_lim : Filter.Tendsto (fun L => finitePressureNat 0 L U T 0 1)
      Filter.atTop (nhds (-C₀)) := by
    have h1 : Filter.Tendsto (fun L => A L + Real.exp (1 / T) * B L)
        Filter.atTop (nhds (Real.exp (-C₀ / T))) := by
      simpa using hA_lim.add (hB_lim.const_mul (Real.exp (1 / T)))
    have h2 : Filter.Tendsto (fun L => T * Real.log (A L + Real.exp (1 / T) * B L))
        Filter.atTop (nhds (T * Real.log (Real.exp (-C₀ / T)))) :=
      ((Real.continuousAt_log (ne_of_gt (Real.exp_pos _))).tendsto.comp h1).const_mul T
    have hT0 : T ≠ 0 := ne_of_gt hT
    have hsimp : T * Real.log (Real.exp (-C₀ / T)) = -C₀ := by
      rw [Real.log_exp]
      field_simp
    rw [hsimp] at h2
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with L hL
    exact (h_ident L hL).2.2.symm
  have hP1' : pressure 0 U T 0 1 = -C₀ :=
    tendsto_nhds_unique (sys.pressure_tendsto 0 1) hFP1_lim
  linarith

/-- **Universal infinite-volume variational lower bound**: every translation-invariant
    admissible state `ω` satisfies `freeEnergyDensity ω μ μ_h ≥ -P(T, μ, μ_h)`.
    Proved directly from `restrict_freeEnergy_le` and `freeEnergyFunc_ge_neg_finitePressure`
    before Theorem 1.1, avoiding any circularity. -/
theorem universal_inf_variational_lower {d : ℕ} {U : Repulsion} {T : ℝ} (hT : 0 < T)
    (sys : InfiniteSystemInput d U T hT) (ω : sys.InfState) (μ μh : ℝ) :
    -pressure d U T μ μh ≤ freeEnergyDensity sys ω μ μh := by
  by_cases hd0 : d = 0
  · subst hd0
    exact False.elim (infiniteSystemInput_zero_false hT sys)
  · exact universal_inf_variational_lower_pos (Nat.one_le_iff_ne_zero.mpr hd0) hT sys ω μ μh

private theorem equilibrium_isSubgrad2 {d : ℕ} (hd : 1 ≤ d) {U : Repulsion} {T : ℝ} (hT : 0 < T)
    (sys : InfiniteSystemInput d U T hT) (μ μh : ℝ) (ω : sys.InfState)
    (heq : IsEquilibrium sys μ μh ω) :
    IsSubgrad2 (fun p : ℝ × ℝ => pressure d U T p.1 p.2) (μ, μh)
      (sys.elecDensity ω, sys.heavyDensity ω) := by
  intro ⟨μ', μh'⟩
  have h1 : -pressure d U T μ' μh' ≤ freeEnergyDensity sys ω μ' μh' :=
    universal_inf_variational_lower_pos hd hT sys ω μ' μh'
  have h2 : freeEnergyDensity sys ω μ μh = -pressure d U T μ μh := heq
  dsimp [freeEnergyDensity] at h1 h2
  linarith

private theorem pressure_convex {d : ℕ} {U : Repulsion} {T : ℝ} (hT : 0 < T)
    (sys : InfiniteSystemInput d U T hT) :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ => pressure d U T p.1 p.2) := by
  refine ⟨convex_univ, ?_⟩
  intro p _ q _ a b ha hb hab
  have h_ev : ∀ᶠ (L : ℕ) in Filter.atTop,
      finitePressureNat d L U T (a • p + b • q).1 (a • p + b • q).2 ≤
        a * finitePressureNat d L U T p.1 p.2 + b * finitePressureNat d L U T q.1 q.2 := by
    filter_upwards [Filter.eventually_ge_atTop 3] with L hL
    letI : NeZero L := neZeroOfThreeLe hL
    have hc := (finitePressure_convex (d := d) (L := L) hL U T hT).2 (Set.mem_univ p) (Set.mem_univ q) ha hb hab
    simpa [finitePressureNat, hL, smul_eq_mul] using hc
  have h_lhs := sys.pressure_tendsto (a • p + b • q).1 (a • p + b • q).2
  have h_rhs := ((sys.pressure_tendsto p.1 p.2).const_mul a).add
    ((sys.pressure_tendsto q.1 q.2).const_mul b)
  have hle := le_of_tendsto_of_tendsto h_lhs h_rhs h_ev
  simpa [smul_eq_mul] using hle

private theorem finitePressure_lip_muh {d L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (U : Repulsion) (T : ℝ) (hT : 0 < T) (μ μh₁ μh₂ : ℝ) :
    |finitePressure d L U T μ μh₁ - finitePressure d L U T μ μh₂| ≤ |μh₁ - μh₂| := by
  have hsub : ∀ a b : ℝ, finitePressure d L U T μ a ≤ finitePressure d L U T μ b + |a - b| := by
    intro a b
    dsimp [finitePressure]
    have hN : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := by
      rw [Nat.cast_pow]
      exact pow_pos (Nat.cast_pos.mpr (by omega)) d
    have hsum_pos : ∀ c : ℝ, 0 < ∑ W : Finset (Torus d L),
        Real.exp (c * (W.card : ℝ) / T + fermionLogZ d L U T μ W) := by
      intro c
      refine Finset.sum_pos (fun W _ => Real.exp_pos _) Finset.univ_nonempty
    have h_term : ∀ W : Finset (Torus d L),
        Real.exp (a * (W.card : ℝ) / T + fermionLogZ d L U T μ W) ≤
          Real.exp (|a - b| * ((L ^ d : ℕ) : ℝ) / T) *
            Real.exp (b * (W.card : ℝ) / T + fermionLogZ d L U T μ W) := by
      intro W
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hcard : (W.card : ℝ) ≤ ((L ^ d : ℕ) : ℝ) := by
        have hc : W.card ≤ Fintype.card (Torus d L) := Finset.card_le_univ W
        have hft : Fintype.card (Torus d L) = L ^ d := by simp [Torus]
        rw [hft] at hc
        exact_mod_cast hc
      have hcard0 : (0 : ℝ) ≤ (W.card : ℝ) := Nat.cast_nonneg _
      have hab : (a - b) * (W.card : ℝ) ≤ |a - b| * ((L ^ d : ℕ) : ℝ) := by
        calc (a - b) * (W.card : ℝ)
            ≤ |a - b| * (W.card : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self _) hcard0
          _ ≤ |a - b| * ((L ^ d : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hcard (abs_nonneg _)
      have hdiv : (a - b) * (W.card : ℝ) / T ≤ |a - b| * ((L ^ d : ℕ) : ℝ) / T :=
        div_le_div_of_nonneg_right hab (le_of_lt hT)
      have hsplit : a * (W.card : ℝ) / T = (a - b) * (W.card : ℝ) / T + b * (W.card : ℝ) / T := by
        ring
      linarith
    have h_sum_le : ∑ W : Finset (Torus d L),
        Real.exp (a * (W.card : ℝ) / T + fermionLogZ d L U T μ W) ≤
          Real.exp (|a - b| * ((L ^ d : ℕ) : ℝ) / T) *
            ∑ W : Finset (Torus d L),
              Real.exp (b * (W.card : ℝ) / T + fermionLogZ d L U T μ W) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun W _ => h_term W)
    have h_log := Real.log_le_log (hsum_pos a) h_sum_le
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (hsum_pos b)), Real.log_exp] at h_log
    have h_mul := mul_le_mul_of_nonneg_left h_log (div_nonneg (le_of_lt hT) (le_of_lt hN))
    have h_simp : (T / ((L ^ d : ℕ) : ℝ)) * (|a - b| * ((L ^ d : ℕ) : ℝ) / T) = |a - b| := by
      have hT0 : T ≠ 0 := ne_of_gt hT
      have hN0 : ((L ^ d : ℕ) : ℝ) ≠ 0 := ne_of_gt hN
      field_simp
    linarith
  rw [abs_le]
  constructor
  · have := hsub μh₂ μh₁
    rw [abs_sub_comm] at this
    linarith
  · have := hsub μh₁ μh₂
    linarith

/-- If `Lseq → ∞` (`3 ≤ Lseq n`) and `μseq → μh_star`, then
    `finitePressure d (Lseq n) U T μ (μseq n) → pressure d U T μ μh_star`. -/
private theorem finitePressure_tendsto_along {d : ℕ} {U : Repulsion} {T : ℝ} (hT : 0 < T)
    (sys : InfiniteSystemInput d U T hT) (μ μh_star : ℝ)
    (Lseq : ℕ → ℕ) (hL3 : ∀ n, 3 ≤ Lseq n) (hLtop : Filter.Tendsto Lseq Filter.atTop Filter.atTop)
    (μseq : ℕ → ℝ) (hμseq : Filter.Tendsto μseq Filter.atTop (nhds μh_star)) :
    Filter.Tendsto
      (fun n : ℕ =>
        letI : NeZero (Lseq n) := neZeroOfThreeLe (hL3 n)
        finitePressure d (Lseq n) U T μ (μseq n))
      Filter.atTop (nhds (pressure d U T μ μh_star)) := by
  have h1 : Filter.Tendsto
      (fun n : ℕ =>
        letI : NeZero (Lseq n) := neZeroOfThreeLe (hL3 n)
        finitePressure d (Lseq n) U T μ μh_star)
      Filter.atTop (nhds (pressure d U T μ μh_star)) := by
    have hcomp := (sys.pressure_tendsto μ μh_star).comp hLtop
    refine hcomp.congr fun n => ?_
    dsimp [Function.comp, finitePressureNat]
    rw [dif_pos (hL3 n)]
  have hdiff : Filter.Tendsto
      (fun n : ℕ =>
        letI : NeZero (Lseq n) := neZeroOfThreeLe (hL3 n)
        finitePressure d (Lseq n) U T μ (μseq n) - finitePressure d (Lseq n) U T μ μh_star)
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_nhds] at hμseq ⊢
    intro ε hε
    filter_upwards [hμseq ε hε] with n hn
    letI : NeZero (Lseq n) := neZeroOfThreeLe (hL3 n)
    rw [Real.dist_eq, sub_zero]
    rw [Real.dist_eq] at hn
    exact lt_of_le_of_lt (finitePressure_lip_muh (hL3 n) U T hT μ (μseq n) μh_star) hn
  simpa using h1.add hdiff

private theorem trace_jensen_convex_comb {d L m : ℕ} [NeZero L] (hL : 3 ≤ L)
    (hEnt : MatrixEntropyInput d)
    (α : Fin m → ℝ) (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i : Fin m, α i = 1)
    (Γ : Fin m → Matrix (Torus d L) (Torus d L) ℂ)
    (hΓ : ∀ i : Fin m, IsOneParticleDM (Γ i)) :
    ∑ i : Fin m, α i * trBinEnt (Γ i) ≤ trBinEnt (∑ i : Fin m, (α i : ℂ) • Γ i) := by
  let φ : Fin m → Torus d L → ℝ := fun i _ => Real.sqrt (α i)
  have hφ_sum : ∀ x : Torus d L, ∑ i : Fin m, (φ i x) ^ 2 = 1 := by
    intro x
    have : ∑ i : Fin m, (Real.sqrt (α i)) ^ 2 = ∑ i : Fin m, α i :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hα0 i)
    rw [this, hα1]
  have h_diag : ∀ i : Fin m,
      diagReal (φ i) = ((Real.sqrt (α i) : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) := by
    intro i
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp [diagReal, φ]
    · simp [diagReal, φ, hxy]
  have hJ := hEnt.opBinEnt_trace_jensen L hL m φ Γ hφ_sum hΓ
  have h_lhs : ∑ i : Fin m, ((diagReal (φ i) * opBinEnt (Γ i) * diagReal (φ i)).trace).re =
      ∑ i : Fin m, α i * trBinEnt (Γ i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h_diag i]
    have hmul : ((Real.sqrt (α i) : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) *
        opBinEnt (Γ i) *
        ((Real.sqrt (α i) : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) =
        (α i : ℂ) • opBinEnt (Γ i) := by
      rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul]
      congr 1
      norm_cast
      rw [← sq, Real.sq_sqrt (hα0 i)]
    rw [hmul, Matrix.trace_smul]
    simp [trBinEnt]
  have h_rhs : (∑ i : Fin m, diagReal (φ i) * Γ i * diagReal (φ i)) =
      ∑ i : Fin m, (α i : ℂ) • Γ i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h_diag i, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul]
    congr 1
    norm_cast
    rw [← sq, Real.sq_sqrt (hα0 i)]
  rw [h_lhs, h_rhs] at hJ
  exact hJ

private theorem heavyDensityFinite_mem {d L : ℕ} [NeZero L] {U : Repulsion}
    (f : State d L U) : heavyDensityFinite f ∈ Set.Icc (0 : ℝ) 1 := by
  have hN : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))) d
  unfold heavyDensityFinite
  refine ⟨?_, ?_⟩
  · apply div_nonneg
    · exact Finset.sum_nonneg fun W _ =>
        mul_nonneg (f.heavyLaw_nonneg W) (Nat.cast_nonneg _)
    · exact le_of_lt hN
  · rw [div_le_iff₀ hN, one_mul]
    calc ∑ W : Finset (Torus d L), f.heavyLaw W * (W.card : ℝ)
        ≤ ∑ W : Finset (Torus d L), f.heavyLaw W * ((L ^ d : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun W _ => ?_
          apply mul_le_mul_of_nonneg_left _ (f.heavyLaw_nonneg W)
          have hc : W.card ≤ Fintype.card (Torus d L) := Finset.card_le_univ W
          have hft : Fintype.card (Torus d L) = L ^ d := by simp [Torus]
          rw [hft] at hc
          exact_mod_cast hc
      _ = (∑ W : Finset (Torus d L), f.heavyLaw W) * ((L ^ d : ℕ) : ℝ) := by
          rw [Finset.sum_mul]
      _ = ((L ^ d : ℕ) : ℝ) := by rw [f.heavyLaw_sum, one_mul]

private theorem freeEnergyFunc_sub_muh {d L : ℕ} [NeZero L] (U : Repulsion) (T μ μh₁ μh₂ : ℝ)
    (f : State d L U) :
    freeEnergyFunc d L U T μ μh₁ f - freeEnergyFunc d L U T μ μh₂ f =
      -(μh₁ - μh₂) * heavyDensityFinite f * ((L ^ d : ℕ) : ℝ) := by
  have hN0 : ((L ^ d : ℕ) : ℝ) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne L))
  unfold freeEnergyFunc heavyDensityFinite
  have hsum :
      (∑ W : Finset (Torus d L),
          f.heavyLaw W * (elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) - μh₁ * (W.card : ℝ))) -
        (∑ W : Finset (Torus d L),
          f.heavyLaw W * (elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) - μh₂ * (W.card : ℝ))) =
        -(μh₁ - μh₂) * ∑ W : Finset (Torus d L), f.heavyLaw W * (W.card : ℝ) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun W _ => ?_
    ring
  have hdiv : -(μh₁ - μh₂) *
      ((∑ W : Finset (Torus d L), f.heavyLaw W * (W.card : ℝ)) / ((L ^ d : ℕ) : ℝ)) *
      ((L ^ d : ℕ) : ℝ) =
      -(μh₁ - μh₂) * ∑ W : Finset (Torus d L), f.heavyLaw W * (W.card : ℝ) := by
    field_simp
  linarith

private theorem elecDensityFinite_mem {d L : ℕ} [NeZero L] {U : Repulsion}
    (f : State d L U) : elecDensityFinite f ∈ Set.Icc (0 : ℝ) 1 := by
  have hN : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))) d
  have htr : ∀ W : Finset (Torus d L),
      0 ≤ (f.dm W).trace.re ∧ (f.dm W).trace.re ≤ ((L ^ d : ℕ) : ℝ) := by
    intro W
    have h1 := (f.dm_admissible W).1
    have hre_eq : (f.dm W).trace.re = ∑ x : Torus d L, (f.dm W x x).re := by
      simp [Matrix.trace, Complex.re_sum]
    rw [hre_eq]
    constructor
    · refine Finset.sum_nonneg fun x _ => ?_
      have hd0 : (0 : ℂ) ≤ f.dm W x x := h1.1.diag_nonneg
      simpa using (Complex.le_def.mp hd0).1
    · calc ∑ x : Torus d L, (f.dm W x x).re
          ≤ ∑ _x : Torus d L, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hd1 : (0 : ℂ) ≤ (1 - f.dm W) x x := h1.2.diag_nonneg
            have hre := (Complex.le_def.mp hd1).1
            simp at hre
            linarith
        _ = ((L ^ d : ℕ) : ℝ) := by simp [Torus]
  unfold elecDensityFinite
  refine ⟨?_, ?_⟩
  · exact div_nonneg
      (Finset.sum_nonneg fun W _ => mul_nonneg (f.heavyLaw_nonneg W) (htr W).1)
      (le_of_lt hN)
  · rw [div_le_iff₀ hN, one_mul]
    calc ∑ W : Finset (Torus d L), f.heavyLaw W * (f.dm W).trace.re
        ≤ ∑ W : Finset (Torus d L), f.heavyLaw W * ((L ^ d : ℕ) : ℝ) :=
          Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left (htr W).2 (f.heavyLaw_nonneg W)
      _ = (∑ W : Finset (Torus d L), f.heavyLaw W) * ((L ^ d : ℕ) : ℝ) := by
          rw [Finset.sum_mul]
      _ = ((L ^ d : ℕ) : ℝ) := by rw [f.heavyLaw_sum, one_mul]

private theorem freeEnergyFunc_sub_mu {d L : ℕ} [NeZero L] (U : Repulsion) (T μ₁ μ₂ μh : ℝ)
    (f : State d L U) :
    freeEnergyFunc d L U T μ₁ μh f - freeEnergyFunc d L U T μ₂ μh f =
      -(μ₁ - μ₂) * elecDensityFinite f * ((L ^ d : ℕ) : ℝ) := by
  have hN0 : ((L ^ d : ℕ) : ℝ) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have helec_diff : ∀ W : Finset (Torus d L),
      elecEnergy U μ₁ W (f.dm W) - elecEnergy U μ₂ W (f.dm W) =
        -(μ₁ - μ₂) * (f.dm W).trace.re := by
    intro W
    unfold elecEnergy
    have hmat : ∀ μ : ℝ,
        (((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) *
            f.dm W).trace).re =
          ((hoppingMatrix d L * f.dm W).trace).re - μ * (f.dm W).trace.re := by
      intro μ
      rw [sub_mul, smul_mul_assoc, one_mul, Matrix.trace_sub, Complex.sub_re, Matrix.trace_smul]
      simp [smul_eq_mul]
    rw [hmat μ₁, hmat μ₂]
    ring
  unfold freeEnergyFunc elecDensityFinite
  have hsum :
      (∑ W : Finset (Torus d L),
          f.heavyLaw W * (elecEnergy U μ₁ W (f.dm W) - T * trBinEnt (f.dm W) - μh * (W.card : ℝ))) -
        (∑ W : Finset (Torus d L),
          f.heavyLaw W * (elecEnergy U μ₂ W (f.dm W) - T * trBinEnt (f.dm W) - μh * (W.card : ℝ))) =
        -(μ₁ - μ₂) * ∑ W : Finset (Torus d L), f.heavyLaw W * (f.dm W).trace.re := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun W _ => ?_
    have hW := helec_diff W
    linarith [congrArg (f.heavyLaw W * ·) hW]
  have hdiv : -(μ₁ - μ₂) *
      ((∑ W : Finset (Torus d L), f.heavyLaw W * (f.dm W).trace.re) / ((L ^ d : ℕ) : ℝ)) *
      ((L ^ d : ℕ) : ℝ) =
      -(μ₁ - μ₂) * ∑ W : Finset (Torus d L), f.heavyLaw W * (f.dm W).trace.re := by
    field_simp
  linarith

private theorem pressure_mono_and_lip {d : ℕ} {U : Repulsion} {T : ℝ} (hT : 0 < T)
    (sys : InfiniteSystemInput d U T hT) :
    (∀ μ₁ μ₂ μh : ℝ, μ₁ ≤ μ₂ →
      0 ≤ pressure d U T μ₂ μh - pressure d U T μ₁ μh ∧
      pressure d U T μ₂ μh - pressure d U T μ₁ μh ≤ μ₂ - μ₁) ∧
    (∀ μ μh₁ μh₂ : ℝ, μh₁ ≤ μh₂ →
      0 ≤ pressure d U T μ μh₂ - pressure d U T μ μh₁ ∧
      pressure d U T μ μh₂ - pressure d U T μ μh₁ ≤ μh₂ - μh₁) ∧
    (∀ p q : ℝ × ℝ,
      |pressure d U T p.1 p.2 - pressure d U T q.1 q.2| ≤ |p.1 - q.1| + |p.2 - q.2|) := by
  have hfin_mu : ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ (a b μh : ℝ),
      ∃ θ ∈ Set.Icc (0 : ℝ) 1,
        finitePressure d L U T b μh - finitePressure d L U T a μh ≤ (b - a) * θ := by
    intro L _ hL a b μh
    have hN : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := by
      rw [Nat.cast_pow]; exact pow_pos (Nat.cast_pos.mpr (by omega)) d
    obtain ⟨f, hf, _⟩ := exists_finitePressure_minimizer hL U T hT b μh
    have hge := freeEnergyFunc_ge_neg_finitePressure hL U T hT a μh f
    have hsub := freeEnergyFunc_sub_mu U T a b μh f
    refine ⟨elecDensityFinite f, elecDensityFinite_mem f, ?_⟩
    have hmul : (finitePressure d L U T b μh - finitePressure d L U T a μh) *
        ((L ^ d : ℕ) : ℝ) ≤ ((b - a) * elecDensityFinite f) * ((L ^ d : ℕ) : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right hmul hN
  have hfin_muh : ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ (μ a b : ℝ),
      ∃ θ ∈ Set.Icc (0 : ℝ) 1,
        finitePressure d L U T μ b - finitePressure d L U T μ a ≤ (b - a) * θ := by
    intro L _ hL μ a b
    have hN : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := by
      rw [Nat.cast_pow]; exact pow_pos (Nat.cast_pos.mpr (by omega)) d
    obtain ⟨f, hf, _⟩ := exists_finitePressure_minimizer hL U T hT μ b
    have hge := freeEnergyFunc_ge_neg_finitePressure hL U T hT μ a f
    have hsub := freeEnergyFunc_sub_muh U T μ a b f
    refine ⟨heavyDensityFinite f, heavyDensityFinite_mem f, ?_⟩
    have hmul : (finitePressure d L U T μ b - finitePressure d L U T μ a) *
        ((L ^ d : ℕ) : ℝ) ≤ ((b - a) * heavyDensityFinite f) * ((L ^ d : ℕ) : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right hmul hN
  have hmu : ∀ μ₁ μ₂ μh : ℝ, μ₁ ≤ μ₂ →
      0 ≤ pressure d U T μ₂ μh - pressure d U T μ₁ μh ∧
      pressure d U T μ₂ μh - pressure d U T μ₁ μh ≤ μ₂ - μ₁ := by
    intro μ₁ μ₂ μh hle
    have hev0 : ∀ᶠ L : ℕ in Filter.atTop,
        0 ≤ finitePressureNat d L U T μ₂ μh - finitePressureNat d L U T μ₁ μh := by
      filter_upwards [Filter.eventually_ge_atTop 3] with L hL
      letI : NeZero L := neZeroOfThreeLe hL
      obtain ⟨θ, hθ, h1⟩ := hfin_mu L hL μ₂ μ₁ μh
      have : (μ₁ - μ₂) * θ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hθ.1
      simpa [finitePressureNat, hL] using (by linarith : 0 ≤ finitePressure d L U T μ₂ μh - finitePressure d L U T μ₁ μh)
    have hev1 : ∀ᶠ L : ℕ in Filter.atTop,
        finitePressureNat d L U T μ₂ μh - finitePressureNat d L U T μ₁ μh ≤ μ₂ - μ₁ := by
      filter_upwards [Filter.eventually_ge_atTop 3] with L hL
      letI : NeZero L := neZeroOfThreeLe hL
      obtain ⟨θ, hθ, h1⟩ := hfin_mu L hL μ₁ μ₂ μh
      have : (μ₂ - μ₁) * θ ≤ μ₂ - μ₁ := by nlinarith [hθ.2]
      simpa [finitePressureNat, hL] using (by linarith : finitePressure d L U T μ₂ μh - finitePressure d L U T μ₁ μh ≤ μ₂ - μ₁)
    have hlim := (sys.pressure_tendsto μ₂ μh).sub (sys.pressure_tendsto μ₁ μh)
    exact ⟨ge_of_tendsto hlim hev0, le_of_tendsto hlim hev1⟩
  have hmuh : ∀ μ μh₁ μh₂ : ℝ, μh₁ ≤ μh₂ →
      0 ≤ pressure d U T μ μh₂ - pressure d U T μ μh₁ ∧
      pressure d U T μ μh₂ - pressure d U T μ μh₁ ≤ μh₂ - μh₁ := by
    intro μ μh₁ μh₂ hle
    have hev0 : ∀ᶠ L : ℕ in Filter.atTop,
        0 ≤ finitePressureNat d L U T μ μh₂ - finitePressureNat d L U T μ μh₁ := by
      filter_upwards [Filter.eventually_ge_atTop 3] with L hL
      letI : NeZero L := neZeroOfThreeLe hL
      obtain ⟨θ, hθ, h1⟩ := hfin_muh L hL μ μh₂ μh₁
      have : (μh₁ - μh₂) * θ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hθ.1
      simpa [finitePressureNat, hL] using (by linarith : 0 ≤ finitePressure d L U T μ μh₂ - finitePressure d L U T μ μh₁)
    have hev1 : ∀ᶠ L : ℕ in Filter.atTop,
        finitePressureNat d L U T μ μh₂ - finitePressureNat d L U T μ μh₁ ≤ μh₂ - μh₁ := by
      filter_upwards [Filter.eventually_ge_atTop 3] with L hL
      letI : NeZero L := neZeroOfThreeLe hL
      obtain ⟨θ, hθ, h1⟩ := hfin_muh L hL μ μh₁ μh₂
      have : (μh₂ - μh₁) * θ ≤ μh₂ - μh₁ := by nlinarith [hθ.2]
      simpa [finitePressureNat, hL] using (by linarith : finitePressure d L U T μ μh₂ - finitePressure d L U T μ μh₁ ≤ μh₂ - μh₁)
    have hlim := (sys.pressure_tendsto μ μh₂).sub (sys.pressure_tendsto μ μh₁)
    exact ⟨ge_of_tendsto hlim hev0, le_of_tendsto hlim hev1⟩
  refine ⟨hmu, hmuh, fun p q => ?_⟩
  have h1 : |pressure d U T p.1 p.2 - pressure d U T q.1 p.2| ≤ |p.1 - q.1| := by
    rcases le_total p.1 q.1 with h | h
    · have ⟨h0, hle⟩ := hmu p.1 q.1 p.2 h
      rw [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact hle
    · have ⟨h0, hle⟩ := hmu q.1 p.1 p.2 h
      rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h)]
      exact hle
  have h2 : |pressure d U T q.1 p.2 - pressure d U T q.1 q.2| ≤ |p.2 - q.2| := by
    rcases le_total p.2 q.2 with h | h
    · have ⟨h0, hle⟩ := hmuh q.1 p.2 q.2 h
      rw [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact hle
    · have ⟨h0, hle⟩ := hmuh q.1 q.2 p.2 h
      rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h)]
      exact hle
  calc |pressure d U T p.1 p.2 - pressure d U T q.1 q.2|
      = |(pressure d U T p.1 p.2 - pressure d U T q.1 p.2) +
          (pressure d U T q.1 p.2 - pressure d U T q.1 q.2)| := by ring_nf
    _ ≤ |pressure d U T p.1 p.2 - pressure d U T q.1 p.2| +
        |pressure d U T q.1 p.2 - pressure d U T q.1 q.2| := abs_add_le _ _
    _ ≤ |p.1 - q.1| + |p.2 - q.2| := add_le_add h1 h2

private theorem subgrad_pressure_props {d : ℕ} {U : Repulsion} {T : ℝ} (hT : 0 < T)
    (sys : InfiniteSystemInput d U T hT) (u g : ℝ × ℝ)
    (hsub : IsSubgrad2 (fun p : ℝ × ℝ => pressure d U T p.1 p.2) u g) :
    g.1 ∈ Set.Icc (0 : ℝ) 1 ∧
    g.2 ∈ Set.Icc (0 : ℝ) 1 ∧
    BddAbove {v : ℝ | ∃ μ μh : ℝ, v = μ * g.1 + μh * g.2 - pressure d U T μ μh} ∧
    freeEnergy d U T g.1 g.2 = u.1 * g.1 + u.2 * g.2 - pressure d U T u.1 u.2 := by
  obtain ⟨hmu, hmuh, _⟩ := pressure_mono_and_lip hT sys
  have hg1_le : g.1 ≤ 1 := by
    have h1 := hsub (u.1 + 1, u.2)
    have h2 := (hmu u.1 (u.1 + 1) u.2 (by linarith)).2
    dsimp at h1; linarith
  have hg1_ge : 0 ≤ g.1 := by
    have h1 := hsub (u.1 - 1, u.2)
    have h2 := (hmu (u.1 - 1) u.1 u.2 (by linarith)).1
    dsimp at h1; linarith
  have hg2_le : g.2 ≤ 1 := by
    have h1 := hsub (u.1, u.2 + 1)
    have h2 := (hmuh u.1 u.2 (u.2 + 1) (by linarith)).2
    dsimp at h1; linarith
  have hg2_ge : 0 ≤ g.2 := by
    have h1 := hsub (u.1, u.2 - 1)
    have h2 := (hmuh u.1 (u.2 - 1) u.2 (by linarith)).1
    dsimp at h1; linarith
  have hub : ∀ v ∈ {v : ℝ | ∃ μ μh : ℝ, v = μ * g.1 + μh * g.2 - pressure d U T μ μh},
      v ≤ u.1 * g.1 + u.2 * g.2 - pressure d U T u.1 u.2 := by
    rintro v ⟨μ, μh, rfl⟩
    have h1 := hsub (μ, μh)
    dsimp at h1
    linarith
  have hmem : u.1 * g.1 + u.2 * g.2 - pressure d U T u.1 u.2 ∈
      {v : ℝ | ∃ μ μh : ℝ, v = μ * g.1 + μh * g.2 - pressure d U T μ μh} :=
    ⟨u.1, u.2, rfl⟩
  have hbdd : BddAbove {v : ℝ | ∃ μ μh : ℝ, v = μ * g.1 + μh * g.2 - pressure d U T μ μh} :=
    ⟨u.1 * g.1 + u.2 * g.2 - pressure d U T u.1 u.2, hub⟩
  refine ⟨⟨hg1_ge, hg1_le⟩, ⟨hg2_ge, hg2_le⟩, hbdd, ?_⟩
  unfold freeEnergy
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup hbdd hmem)

private theorem isSubgrad2_of_hasFDerivAt_convex {f : ℝ × ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (u g : ℝ × ℝ)
    (hd : HasFDerivAt f
      (g.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + g.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) u) :
    IsSubgrad2 f u g := by
  intro q
  let ψ : ℝ → ℝ × ℝ := fun t => u + t • (q - u)
  have hψ : HasDerivAt ψ (q - u) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • (q - u)) ((1 : ℝ) • (q - u)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (q - u)
    simpa [ψ, one_smul] using h1.const_add u
  have hψ0 : ψ 0 = u := by simp [ψ]
  have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (hψ0.symm ▸ hd) hψ
  have hlim : Filter.Tendsto
      (fun t : ℝ => (f (ψ t) - f (ψ 0)) / t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (g.1 * (q.1 - u.1) + g.2 * (q.2 - u.2))) := by
    have h1 := hcomp.tendsto_slope_zero_right
    simpa [Function.comp, smul_eq_mul, div_eq_inv_mul] using h1
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (f (ψ t) - f (ψ 0)) / t ≤ f q - f u := by
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, by norm_num,
        fun t ht => ⟨ht.2, ht.1⟩⟩
    filter_upwards [hIoo] with t ⟨ht0, ht1⟩
    rw [div_le_iff₀ ht0]
    have hcomb : ψ t = (1 - t) • u + t • q := by
      ext <;> simp [ψ, smul_eq_mul] <;> ring
    have hc := hf.2 (Set.mem_univ u) (Set.mem_univ q)
      (by linarith : 0 ≤ 1 - t) (le_of_lt ht0) (by ring)
    rw [← hcomb] at hc
    simp only [smul_eq_mul] at hc
    rw [hψ0]
    linarith
  have hle := le_of_tendsto hlim hev
  linarith

private def shiftEquiv {d L : ℕ} (t : Torus d L) : Torus d L ≃ Torus d L where
  toFun := fun x => x + t
  invFun := fun x => x - t
  left_inv := fun x => add_sub_cancel_right x t
  right_inv := fun x => sub_add_cancel x t

private def shiftFinsetEquiv {d L : ℕ} [NeZero L] (t : Torus d L) :
    Finset (Torus d L) ≃ Finset (Torus d L) where
  toFun := fun W => W.image (· + t)
  invFun := fun W => W.image (· - t)
  left_inv := fun W => by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hx
      exact ⟨x + t, ⟨x, hx, rfl⟩, by simp⟩
  right_inv := fun W => by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hx
      exact ⟨x - t, ⟨x, hx, rfl⟩, by simp⟩

private def shiftStarAlgEquiv {d L : ℕ} [NeZero L] (t : Torus d L) :
    Matrix (Torus d L) (Torus d L) ℂ ≃⋆ₐ[ℂ] Matrix (Torus d L) (Torus d L) ℂ :=
  { (Matrix.reindexAlgEquiv ℂ ℂ (shiftEquiv t)).toRingEquiv with
    map_smul' := fun c M => by
      ext x y
      simp [Matrix.reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply]
    map_star' := fun M => by
      ext x y
      simp [Matrix.reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] }

private theorem shift_torusAdj {d L : ℕ} (t x y : Torus d L) :
    torusAdj (x - t) (y - t) ↔ torusAdj x y := by
  unfold torusAdj
  constructor
  · rintro ⟨j, hij, hstep⟩
    refine ⟨j, fun i hi => ?_, ?_⟩
    · have := hij i hi
      exact sub_left_inj.mp this
    · rcases hstep with h1 | h1
      · left
        have h1' : y j - t j = x j - t j + 1 := h1
        calc y j = (y j - t j) + t j := (sub_add_cancel _ _).symm
          _ = (x j - t j + 1) + t j := by rw [h1']
          _ = x j + 1 := by ring
      · right
        have h1' : x j - t j = y j - t j + 1 := h1
        calc x j = (x j - t j) + t j := (sub_add_cancel _ _).symm
          _ = (y j - t j + 1) + t j := by rw [h1']
          _ = y j + 1 := by ring
  · rintro ⟨j, hij, hstep⟩
    refine ⟨j, fun i hi => by simp [hij i hi], ?_⟩
    rcases hstep with h1 | h1
    · left; dsimp; rw [h1]; ring
    · right; dsimp; rw [h1]; ring

private theorem shift_hoppingMatrix {d L : ℕ} [NeZero L] (t : Torus d L) :
    shiftStarAlgEquiv t (hoppingMatrix d L) = hoppingMatrix d L := by
  ext x y
  change hoppingMatrix d L (x - t) (y - t) = hoppingMatrix d L x y
  simp only [hoppingMatrix, shift_torusAdj]

private theorem shift_admissibleDM {d L : ℕ} [NeZero L] (U : Repulsion) (t : Torus d L)
    (W : Finset (Torus d L)) (Γ : Matrix (Torus d L) (Torus d L) ℂ)
    (hΓ : AdmissibleDM U (W.image (· - t)) Γ) :
    AdmissibleDM U W (shiftStarAlgEquiv t Γ) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change (Γ.submatrix (shiftEquiv t).symm (shiftEquiv t).symm).PosSemidef
    exact hΓ.1.1.submatrix (shiftEquiv t).symm
  · have h1 : (1 : Matrix (Torus d L) (Torus d L) ℂ) - shiftStarAlgEquiv t Γ =
        shiftStarAlgEquiv t (1 - Γ) := by
      rw [map_sub, map_one]
    rw [h1]
    change ((1 - Γ).submatrix (shiftEquiv t).symm (shiftEquiv t).symm).PosSemidef
    exact hΓ.1.2.submatrix (shiftEquiv t).symm
  · intro hU x hx y
    change Γ (x - t) (y - t) = 0
    exact hΓ.2 hU (x - t) (Finset.mem_image_of_mem _ hx) (y - t)

private theorem shift_elecEnergy {d L : ℕ} [NeZero L] (U : Repulsion) (μ : ℝ) (t : Torus d L)
    (W : Finset (Torus d L)) (Γ : Matrix (Torus d L) (Torus d L) ℂ) :
    elecEnergy U μ W (shiftStarAlgEquiv t Γ) = elecEnergy U μ (W.image (· - t)) Γ := by
  unfold elecEnergy
  have htr : ∀ M : Matrix (Torus d L) (Torus d L) ℂ,
      (shiftStarAlgEquiv t M).trace = M.trace := by
    intro M
    change ∑ x : Torus d L, M (x - t) (x - t) = ∑ x : Torus d L, M x x
    simpa [shiftEquiv, sub_eq_add_neg] using Equiv.sum_comp (shiftEquiv (-t)) (fun x => M x x)
  have h1 : (hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) *
      shiftStarAlgEquiv t Γ =
      shiftStarAlgEquiv t
        ((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) * Γ) := by
    rw [map_mul, map_sub, shift_hoppingMatrix, map_smul, map_one]
  rw [h1, htr]
  congr 1
  cases U with
  | infinite => rfl
  | finite u =>
    dsimp only
    congr 1
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun x _ => rfl
    · intro x _ y _ hxy
      exact sub_left_inj.mp hxy

private theorem shift_trBinEnt {d L : ℕ} [NeZero L] (t : Torus d L)
    (Γ : Matrix (Torus d L) (Torus d L) ℂ) (hΓ : Γ.IsHermitian) :
    trBinEnt (shiftStarAlgEquiv t Γ) = trBinEnt Γ := by
  unfold trBinEnt opBinEnt
  have hcont_φ : Continuous (shiftStarAlgEquiv t) :=
    continuous_pi fun x => continuous_pi fun y => (continuous_apply (y - t)).comp (continuous_apply (x - t))
  have hsa : IsSelfAdjoint Γ := hΓ
  have hsa' : IsSelfAdjoint (shiftStarAlgEquiv t Γ) := by
    show star (shiftStarAlgEquiv t Γ) = shiftStarAlgEquiv t Γ
    rw [← map_star, hsa]
  have hcfc : cfc binEnt (shiftStarAlgEquiv t Γ) = shiftStarAlgEquiv t (cfc binEnt Γ) := by
    have hcont : Continuous binEnt := by
      unfold binEnt
      fun_prop
    exact (StarAlgHomClass.map_cfc (shiftStarAlgEquiv t) binEnt Γ (hφ := hcont_φ) (ha := hsa) (hφa := hsa')).symm
  rw [hcfc]
  congr 1
  change ∑ x : Torus d L, cfc binEnt Γ (x - t) (x - t) = ∑ x : Torus d L, cfc binEnt Γ x x
  simpa [shiftEquiv, sub_eq_add_neg] using Equiv.sum_comp (shiftEquiv (-t)) (fun x => cfc binEnt Γ x x)

/-- Translation-averaging a finite-volume state preserves `heavyDensityFinite`, makes `heavyLaw`
    translation-invariant, and does not increase `freeEnergyFunc`. -/
private theorem exists_translation_avg_state {d L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (hEnt : MatrixEntropyInput d)
    (U : Repulsion) (T : ℝ) (hT : 0 < T) (μ μh : ℝ) (f : State d L U) :
    ∃ favg : State d L U,
      heavyDensityFinite favg = heavyDensityFinite f ∧
      freeEnergyFunc d L U T μ μh favg ≤ freeEnergyFunc d L U T μ μh f ∧
      (∀ (t : Torus d L) (W : Finset (Torus d L)),
        favg.heavyLaw (W.image (· + t)) = favg.heavyLaw W) := by
  have hN_pos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact pow_pos (Nat.cast_pos.mpr (by omega)) d
  have hN0 : ((L ^ d : ℕ) : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hcard_torus : (Fintype.card (Torus d L) : ℝ) = ((L ^ d : ℕ) : ℝ) := by
    simp [Torus]
  let Pavg : Finset (Torus d L) → ℝ := fun W =>
    (∑ t : Torus d L, f.heavyLaw (W.image (· - t))) / ((L ^ d : ℕ) : ℝ)
  have hPavg_nonneg : ∀ W, 0 ≤ Pavg W := fun W =>
    div_nonneg (Finset.sum_nonneg fun t _ => f.heavyLaw_nonneg _) (le_of_lt hN_pos)
  have hPavg_sum : ∑ W : Finset (Torus d L), Pavg W = 1 := by
    dsimp [Pavg]
    rw [← Finset.sum_div, Finset.sum_comm]
    have hinner : ∀ t : Torus d L,
        (∑ W : Finset (Torus d L), f.heavyLaw (W.image (· - t))) = 1 := by
      intro t
      rw [← f.heavyLaw_sum]
      simpa [shiftFinsetEquiv, sub_eq_add_neg] using Equiv.sum_comp (shiftFinsetEquiv (-t)) f.heavyLaw
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard_torus, div_self hN0]
  have hPavg_inv : ∀ (s : Torus d L) (W : Finset (Torus d L)),
      Pavg (W.image (· + s)) = Pavg W := by
    intro s W
    dsimp [Pavg]
    congr 1
    have hrew : ∀ t : Torus d L,
        (W.image (· + s)).image (· - t) = W.image (· - (t - s)) := by
      intro t
      ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, by ring⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z + s, ⟨z, hz, rfl⟩, by ring⟩
    simp_rw [hrew]
    simpa [shiftEquiv, sub_eq_add_neg] using Equiv.sum_comp (shiftEquiv (-s)) (fun t => f.heavyLaw (W.image (· - t)))
  let Γ0 : Finset (Torus d L) → Matrix (Torus d L) (Torus d L) ℂ := fun _ => 0
  have hΓ0_adm : ∀ W : Finset (Torus d L), AdmissibleDM U W 0 := by
    intro W
    refine ⟨⟨Matrix.PosSemidef.zero, ?_⟩, fun _ _ _ _ => rfl⟩
    rw [sub_zero]
    exact Matrix.PosSemidef.one
  let dmAvg : Finset (Torus d L) → Matrix (Torus d L) (Torus d L) ℂ := fun W =>
    if hPW : 0 < Pavg W then
      ∑ t : Torus d L,
        (((f.heavyLaw (W.image (· - t)) / ((L ^ d : ℕ) : ℝ)) / Pavg W : ℝ) : ℂ) •
          shiftStarAlgEquiv t (f.dm (W.image (· - t)))
    else 0
  have hα_props : ∀ W : Finset (Torus d L), 0 < Pavg W →
      (∀ t : Torus d L, 0 ≤ (f.heavyLaw (W.image (· - t)) / ((L ^ d : ℕ) : ℝ)) / Pavg W) ∧
      (∑ t : Torus d L, (f.heavyLaw (W.image (· - t)) / ((L ^ d : ℕ) : ℝ)) / Pavg W) = 1 := by
    intro W hPW
    refine ⟨fun t => div_nonneg (div_nonneg (f.heavyLaw_nonneg _) (le_of_lt hN_pos)) (le_of_lt hPW),
      ?_⟩
    rw [← Finset.sum_div, ← Finset.sum_div]
    exact div_self (ne_of_gt hPW)
  have hdmAvg_adm : ∀ W : Finset (Torus d L), AdmissibleDM U W (dmAvg W) := by
    intro W
    dsimp [dmAvg]
    split_ifs with hPW
    · obtain ⟨hα0, hα1⟩ := hα_props W hPW
      let α : Torus d L → ℝ := fun t =>
        (f.heavyLaw (W.image (· - t)) / ((L ^ d : ℕ) : ℝ)) / Pavg W
      let M : Torus d L → Matrix (Torus d L) (Torus d L) ℂ := fun t =>
        shiftStarAlgEquiv t (f.dm (W.image (· - t)))
      have hM_adm : ∀ t : Torus d L, AdmissibleDM U W (M t) := fun t =>
        shift_admissibleDM U t W _ (f.dm_admissible _)
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact Matrix.posSemidef_sum _ fun t _ => (hM_adm t).1.1.smul (hα0 t)
      · have h1 : (1 : Matrix (Torus d L) (Torus d L) ℂ) - ∑ t : Torus d L, (α t : ℂ) • M t =
            ∑ t : Torus d L, (α t : ℂ) • (1 - M t) := by
          simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
          have hsumC : (∑ t : Torus d L, (α t : ℂ)) = 1 := by exact_mod_cast hα1
          rw [hsumC, one_smul]
        change (1 - ∑ t : Torus d L, (α t : ℂ) • M t).PosSemidef
        rw [h1]
        exact Matrix.posSemidef_sum _ fun t _ => by
          have heq : (α t : ℂ) • (1 - M t) = (α t : ℝ) • (1 - M t) := by
            ext x y; simp [Complex.real_smul]
          rw [heq]
          exact (hM_adm t).1.2.smul (hα0 t)
      · intro hU x hx y
        change (∑ t : Torus d L, (α t : ℂ) • M t) x y = 0
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [(hM_adm t).2 hU x hx y, mul_zero]
    · exact hΓ0_adm W
  let favg : State d L U := ⟨Pavg, hPavg_nonneg, hPavg_sum, dmAvg, hdmAvg_adm⟩
  have hcard_shift : ∀ (t : Torus d L) (W : Finset (Torus d L)),
      (W.image (· - t)).card = W.card := by
    intro t W
    exact Finset.card_image_of_injective W (fun x y h => sub_left_inj.mp h)
  have hg_eq : heavyDensityFinite favg = heavyDensityFinite f := by
    unfold heavyDensityFinite
    congr 1
    change ∑ W : Finset (Torus d L), Pavg W * (W.card : ℝ) =
      ∑ W : Finset (Torus d L), f.heavyLaw W * (W.card : ℝ)
    dsimp [Pavg]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ t : Torus d L,
        (∑ W : Finset (Torus d L), f.heavyLaw (W.image (· - t)) * (W.card : ℝ)) =
          ∑ W : Finset (Torus d L), f.heavyLaw W * (W.card : ℝ) := by
      intro t
      have h1 : ∀ W : Finset (Torus d L),
          f.heavyLaw (W.image (· - t)) * (W.card : ℝ) =
            f.heavyLaw (W.image (· - t)) * ((W.image (· - t)).card : ℝ) := by
        intro W; rw [hcard_shift]
      simp_rw [h1]
      simpa [shiftFinsetEquiv, sub_eq_add_neg] using Equiv.sum_comp (shiftFinsetEquiv (-t)) (fun W => f.heavyLaw W * (W.card : ℝ))
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_torus,
      mul_div_cancel_left₀ _ hN0]
  -- Free energy inequality: elecEnergy is linear, trBinEnt is concave, shannonEnt is concave!
  have h_elec_term :
      (∑ W : Finset (Torus d L), Pavg W *
          (elecEnergy U μ W (dmAvg W) - μh * (W.card : ℝ))) =
        ∑ W : Finset (Torus d L), f.heavyLaw W *
          (elecEnergy U μ W (f.dm W) - μh * (W.card : ℝ)) := by
    have hW_eq : ∀ W : Finset (Torus d L),
        Pavg W * (elecEnergy U μ W (dmAvg W) - μh * (W.card : ℝ)) =
          (∑ t : Torus d L, f.heavyLaw (W.image (· - t)) *
            (elecEnergy U μ (W.image (· - t)) (f.dm (W.image (· - t))) -
              μh * ((W.image (· - t)).card : ℝ))) / ((L ^ d : ℕ) : ℝ) := by
      intro W
      by_cases hPW : 0 < Pavg W
      · have hPW0 : Pavg W ≠ 0 := ne_of_gt hPW
        have hdm : dmAvg W = ∑ t : Torus d L,
            (((f.heavyLaw (W.image (· - t)) / ((L ^ d : ℕ) : ℝ)) / Pavg W : ℝ) : ℂ) •
              shiftStarAlgEquiv t (f.dm (W.image (· - t))) := dif_pos hPW
        have helec_lin : ∀ (α : Torus d L → ℝ)
            (M : Torus d L → Matrix (Torus d L) (Torus d L) ℂ),
            elecEnergy U μ W (∑ t : Torus d L, (α t : ℂ) • M t) =
              ∑ t : Torus d L, α t * elecEnergy U μ W (M t) := by
          intro α M
          unfold elecEnergy
          rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
          have htr_smul : ∀ t : Torus d L,
              (((hoppingMatrix d L - (μ : ℂ) • 1) * ((α t : ℂ) • M t)).trace).re =
                α t * (((hoppingMatrix d L - (μ : ℂ) • 1) * M t).trace).re := by
            intro t
            rw [mul_smul_comm, Matrix.trace_smul]
            simp [smul_eq_mul]
          simp_rw [htr_smul]
          cases U with
          | infinite => dsimp only; simp
          | finite u =>
            dsimp only
            have hfin : u * (∑ x ∈ W, ((∑ t : Torus d L, (α t : ℂ) • M t) x x).re) =
                ∑ t : Torus d L, α t * (u * ∑ x ∈ W, (M t x x).re) := by
              simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [← Finset.mul_sum]
              ring
            rw [hfin, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t _ => by ring
        rw [hdm, helec_lin]
        simp_rw [shift_elecEnergy, hcard_shift]
        have hP_expand : Pavg W * (μh * (W.card : ℝ)) =
            (∑ t : Torus d L, (f.heavyLaw (W.image (· - t)) / ((L ^ d : ℕ) : ℝ)) *
              (μh * (W.card : ℝ))) := by
          dsimp [Pavg]
          rw [← Finset.sum_mul, ← Finset.sum_div, div_mul_eq_mul_div]
        rw [mul_sub, Finset.mul_sum, hP_expand, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun t _ => ?_
        field_simp
      · have hPW_zero : Pavg W = 0 := le_antisymm (not_lt.mp hPW) (hPavg_nonneg W)
        have hall_zero : ∀ t : Torus d L, f.heavyLaw (W.image (· - t)) = 0 := by
          intro t
          have hsum0 : ∑ s : Torus d L, f.heavyLaw (W.image (· - s)) = 0 := by
            dsimp [Pavg] at hPW_zero
            exact (div_eq_zero_iff.mp hPW_zero).resolve_right hN0
          exact (Finset.sum_eq_zero_iff_of_nonneg fun s _ => f.heavyLaw_nonneg _).mp hsum0 t
            (Finset.mem_univ t)
        simp [hPW_zero, hall_zero]
    simp_rw [hW_eq, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have hinner : ∀ t : Torus d L,
        (∑ W : Finset (Torus d L), f.heavyLaw (W.image (· - t)) *
          (elecEnergy U μ (W.image (· - t)) (f.dm (W.image (· - t))) -
            μh * ((W.image (· - t)).card : ℝ))) =
          ∑ W : Finset (Torus d L), f.heavyLaw W *
            (elecEnergy U μ W (f.dm W) - μh * (W.card : ℝ)) := by
      intro t
      simpa [shiftFinsetEquiv, sub_eq_add_neg] using Equiv.sum_comp (shiftFinsetEquiv (-t))
        (fun W => f.heavyLaw W * (elecEnergy U μ W (f.dm W) - μh * (W.card : ℝ)))
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_torus,
      mul_div_cancel_left₀ _ hN0]
  -- Operator entropy concavity term
  have h_opEnt_term :
      ∑ W : Finset (Torus d L), f.heavyLaw W * trBinEnt (f.dm W) ≤
        ∑ W : Finset (Torus d L), Pavg W * trBinEnt (dmAvg W) := by
    let eTorus : Fin (Fintype.card (Torus d L)) ≃ Torus d L :=
      (Fintype.equivFin (Torus d L)).symm
    have hW_le : ∀ W : Finset (Torus d L),
        (∑ t : Torus d L, f.heavyLaw (W.image (· - t)) *
          trBinEnt (f.dm (W.image (· - t)))) / ((L ^ d : ℕ) : ℝ) ≤
          Pavg W * trBinEnt (dmAvg W) := by
      intro W
      by_cases hPW : 0 < Pavg W
      · have hPW0 : Pavg W ≠ 0 := ne_of_gt hPW
        obtain ⟨hα0, hα1⟩ := hα_props W hPW
        let α : Fin (Fintype.card (Torus d L)) → ℝ := fun i =>
          (f.heavyLaw (W.image (· - eTorus i)) / ((L ^ d : ℕ) : ℝ)) / Pavg W
        let Γi : Fin (Fintype.card (Torus d L)) → Matrix (Torus d L) (Torus d L) ℂ := fun i =>
          shiftStarAlgEquiv (eTorus i) (f.dm (W.image (· - eTorus i)))
        have hαi0 : ∀ i, 0 ≤ α i := fun i => hα0 (eTorus i)
        have hαi1 : ∑ i, α i = 1 := by
          rw [Equiv.sum_comp eTorus (fun t => (f.heavyLaw (W.image (· - t)) / ((L ^ d : ℕ) : ℝ)) / Pavg W)]
          exact hα1
        have hΓi_dm : ∀ i, IsOneParticleDM (Γi i) := fun i =>
          (shift_admissibleDM U (eTorus i) W _ (f.dm_admissible _)).1
        have hJ := trace_jensen_convex_comb hL hEnt α hαi0 hαi1 Γi hΓi_dm
        have hsum_lhs : ∑ i, α i * trBinEnt (Γi i) =
            ((∑ t : Torus d L, f.heavyLaw (W.image (· - t)) *
              trBinEnt (f.dm (W.image (· - t)))) / ((L ^ d : ℕ) : ℝ)) / Pavg W := by
          dsimp [α, Γi]
          have hsh : ∀ i, trBinEnt (shiftStarAlgEquiv (eTorus i) (f.dm (W.image (· - eTorus i)))) =
              trBinEnt (f.dm (W.image (· - eTorus i))) := fun i =>
            shift_trBinEnt (eTorus i) _ (f.dm_admissible _).1.1.isHermitian
          simp_rw [hsh]
          rw [Equiv.sum_comp eTorus
            (fun t => ((f.heavyLaw (W.image (· - t)) / ((L ^ d : ℕ) : ℝ)) / Pavg W) *
              trBinEnt (f.dm (W.image (· - t))))]
          simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
        have hsum_rhs : (∑ i, (α i : ℂ) • Γi i) = dmAvg W := by
          dsimp [dmAvg]
          rw [if_pos hPW]
          exact Equiv.sum_comp eTorus (fun t =>
            (((f.heavyLaw (W.image (· - t)) / ((L ^ d : ℕ) : ℝ)) / Pavg W : ℝ) : ℂ) •
              shiftStarAlgEquiv t (f.dm (W.image (· - t))))
        rw [hsum_lhs, hsum_rhs, div_le_iff₀ hPW] at hJ
        linarith
      · have hPW_zero : Pavg W = 0 := le_antisymm (not_lt.mp hPW) (hPavg_nonneg W)
        have hall_zero : ∀ t : Torus d L, f.heavyLaw (W.image (· - t)) = 0 := by
          intro t
          have hsum0 : ∑ s : Torus d L, f.heavyLaw (W.image (· - s)) = 0 := by
            dsimp [Pavg] at hPW_zero
            exact (div_eq_zero_iff.mp hPW_zero).resolve_right hN0
          exact (Finset.sum_eq_zero_iff_of_nonneg fun s _ => f.heavyLaw_nonneg _).mp hsum0 t
            (Finset.mem_univ t)
        simp [hPW_zero, hall_zero]
    have hsum_eq : (∑ W : Finset (Torus d L),
        (∑ t : Torus d L, f.heavyLaw (W.image (· - t)) *
          trBinEnt (f.dm (W.image (· - t)))) / ((L ^ d : ℕ) : ℝ)) =
        ∑ W : Finset (Torus d L), f.heavyLaw W * trBinEnt (f.dm W) := by
      rw [← Finset.sum_div, Finset.sum_comm]
      have hinner : ∀ t : Torus d L,
          (∑ W : Finset (Torus d L), f.heavyLaw (W.image (· - t)) *
            trBinEnt (f.dm (W.image (· - t)))) =
            ∑ W : Finset (Torus d L), f.heavyLaw W * trBinEnt (f.dm W) := fun t => by
        simpa [shiftFinsetEquiv, sub_eq_add_neg] using
          Equiv.sum_comp (shiftFinsetEquiv (-t)) (fun W => f.heavyLaw W * trBinEnt (f.dm W))
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_torus,
        mul_div_cancel_left₀ _ hN0]
    rw [← hsum_eq]
    exact Finset.sum_le_sum fun W _ => hW_le W
  -- Classical Shannon entropy concavity term
  have h_shannon_term : shannonEnt f.heavyLaw ≤ shannonEnt Pavg := by
    unfold shannonEnt
    rw [neg_le_neg_iff]
    have hW_jensen : ∀ W : Finset (Torus d L),
        Pavg W * Real.log (Pavg W) ≤
          ∑ t : Torus d L, ((1 : ℝ) / ((L ^ d : ℕ) : ℝ)) *
            (f.heavyLaw (W.image (· - t)) * Real.log (f.heavyLaw (W.image (· - t)))) := by
      intro W
      have hw0 : ∀ t ∈ (Finset.univ : Finset (Torus d L)),
          0 ≤ (1 : ℝ) / ((L ^ d : ℕ) : ℝ) := fun _ _ => by positivity
      have hw1 : ∑ _t ∈ (Finset.univ : Finset (Torus d L)),
          (1 : ℝ) / ((L ^ d : ℕ) : ℝ) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_torus,
          mul_one_div_cancel hN0]
      have hp_mem : ∀ t ∈ (Finset.univ : Finset (Torus d L)),
          f.heavyLaw (W.image (· - t)) ∈ Set.Ici (0 : ℝ) :=
        fun t _ => f.heavyLaw_nonneg _
      have hJ := Real.convexOn_mul_log.map_sum_le hw0 hw1 hp_mem
      have havg_eq : (∑ t ∈ (Finset.univ : Finset (Torus d L)),
          ((1 : ℝ) / ((L ^ d : ℕ) : ℝ)) • f.heavyLaw (W.image (· - t))) = Pavg W := by
        dsimp [Pavg]
        simp only [smul_eq_mul, one_div, inv_mul_eq_div]
        rw [← Finset.sum_div]
      rw [havg_eq] at hJ
      simpa [smul_eq_mul] using hJ
    calc ∑ W : Finset (Torus d L), Pavg W * Real.log (Pavg W)
        ≤ ∑ W : Finset (Torus d L), ∑ t : Torus d L, ((1 : ℝ) / ((L ^ d : ℕ) : ℝ)) *
            (f.heavyLaw (W.image (· - t)) * Real.log (f.heavyLaw (W.image (· - t)))) :=
          Finset.sum_le_sum fun W _ => hW_jensen W
      _ = ∑ t : Torus d L, ((1 : ℝ) / ((L ^ d : ℕ) : ℝ)) *
            ∑ W : Finset (Torus d L),
              (f.heavyLaw (W.image (· - t)) * Real.log (f.heavyLaw (W.image (· - t)))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ W : Finset (Torus d L), f.heavyLaw W * Real.log (f.heavyLaw W) := by
          have hinner : ∀ t : Torus d L,
              (∑ W : Finset (Torus d L),
                f.heavyLaw (W.image (· - t)) * Real.log (f.heavyLaw (W.image (· - t)))) =
                ∑ W : Finset (Torus d L), f.heavyLaw W * Real.log (f.heavyLaw W) := fun t => by
            simpa [shiftFinsetEquiv, sub_eq_add_neg] using
              Equiv.sum_comp (shiftFinsetEquiv (-t)) (fun W => f.heavyLaw W * Real.log (f.heavyLaw W))
          simp_rw [hinner]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_torus, ← mul_assoc,
            mul_one_div_cancel hN0, one_mul]
  refine ⟨favg, hg_eq, ?_, hPavg_inv⟩
  unfold freeEnergyFunc
  change (∑ W : Finset (Torus d L), Pavg W *
      (elecEnergy U μ W (dmAvg W) - T * trBinEnt (dmAvg W) - μh * (W.card : ℝ))) -
    T * shannonEnt Pavg ≤
    (∑ W : Finset (Torus d L), f.heavyLaw W *
      (elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) - μh * (W.card : ℝ))) -
    T * shannonEnt f.heavyLaw
  have hsplit : ∀ (P : Finset (Torus d L) → ℝ)
      (dm : Finset (Torus d L) → Matrix (Torus d L) (Torus d L) ℂ),
      (∑ W : Finset (Torus d L), P W *
        (elecEnergy U μ W (dm W) - T * trBinEnt (dm W) - μh * (W.card : ℝ))) =
        (∑ W : Finset (Torus d L), P W * (elecEnergy U μ W (dm W) - μh * (W.card : ℝ))) -
          T * (∑ W : Finset (Torus d L), P W * trBinEnt (dm W)) := by
    intro P dm
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun W _ => by ring
  rw [hsplit Pavg dmAvg, hsplit f.heavyLaw f.dm, h_elec_term]
  nlinarith [h_opEnt_term, h_shannon_term, hT]

/-- Approximate minimizers of `phiE` and `phiH` exist for every `δ > 0`. -/
private theorem exists_phi_approx_minimizers {d L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (U : Repulsion) (T μ μh b : ℝ) (hT : 0 < T) (hb0 : 0 ≤ b) (s : ℕ) (hs : 1 ≤ s) (δ : ℝ) (hδ : 0 < δ) :
    phiH d L U T μ μh b s ≤ -μh ∧
    (∃ Φe : State d L U,
      restrictedFe d L U T μ μh b s Φe / ((L ^ d : ℕ) : ℝ) ≤ phiE d L U T μ μh b s + δ) ∧
    (∃ Φh : State d L U,
      restrictedFh d L U T μ μh b s Φh / ((L ^ d : ℕ) : ℝ) ≤ phiH d L U T μ μh b s + δ) := by
  have hN_pos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact pow_pos (Nat.cast_pos.mpr (by omega)) d
  have hN0 : ((L ^ d : ℕ) : ℝ) ≠ 0 := ne_of_gt hN_pos
  -- Full-heavy witness state: W = univ, dm = 0
  let fFull : State d L U :=
    { heavyLaw := fun W => if W = Finset.univ then 1 else 0
      heavyLaw_nonneg := fun W => by split_ifs <;> norm_num
      heavyLaw_sum := by simp
      dm := fun _ => 0
      dm_admissible := fun _ =>
        ⟨⟨Matrix.PosSemidef.zero, by rw [sub_zero]; exact Matrix.PosSemidef.one⟩,
          fun _ _ _ _ => rfl⟩ }
  have hfFull_g : heavyDensityFinite fFull = 1 := by
    unfold heavyDensityFinite
    have hcard : ((Finset.univ : Finset (Torus d L)).card : ℝ) = ((L ^ d : ℕ) : ℝ) := by
      simp [Torus]
    simp [fFull, hcard, div_self hN0]
  have htrBinEnt_zero : trBinEnt (0 : Matrix (Torus d L) (Torus d L) ℂ) = 0 := by
    unfold trBinEnt opBinEnt
    have hH : (0 : Matrix (Torus d L) (Torus d L) ℂ).IsHermitian := Matrix.isHermitian_zero
    have heig : ∀ j : Torus d L, hH.eigenvalues j = 0 := by
      intro j
      have hv := hH.mulVec_eigenvectorBasis j
      rw [Matrix.zero_mulVec] at hv
      have hne : (hH.eigenvectorBasis j : Torus d L → ℂ) ≠ 0 := by
        intro h0
        have hn := hH.eigenvectorBasis.orthonormal.1 j
        have h0' : hH.eigenvectorBasis j = 0 := by ext i; exact congr_fun h0 i
        rw [h0', norm_zero] at hn; norm_num at hn
      have hv' : (hH.eigenvalues j : ℂ) • (hH.eigenvectorBasis j : Torus d L → ℂ) = 0 := by
        simpa [Complex.real_smul] using hv.symm
      rcases smul_eq_zero.mp hv' with hc | hz
      · exact_mod_cast hc
      · exact absurd hz hne
    rw [hH.cfc_eq]
    have hdiag0 : (Matrix.diagonal (fun j => (binEnt (hH.eigenvalues j) : ℂ))) = 0 := by
      ext x y; simp [Matrix.diagonal_apply, heig, binEnt]
    change (((hH.eigenvectorUnitary : Matrix (Torus d L) (Torus d L) ℂ) *
      Matrix.diagonal (fun j => (binEnt (hH.eigenvalues j) : ℂ)) *
      (hH.eigenvectorUnitary : Matrix (Torus d L) (Torus d L) ℂ)ᴴ).trace).re = 0
    rw [hdiag0, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
  have helec_zero : ∀ W : Finset (Torus d L),
      elecEnergy U μ W (0 : Matrix (Torus d L) (Torus d L) ℂ) = 0 := by
    intro W
    unfold elecEnergy
    rw [mul_zero, Matrix.trace_zero, Complex.zero_re, zero_add]
    cases U with
    | infinite => rfl
    | finite u => simp
  have hshannon_fFull : shannonEnt fFull.heavyLaw = 0 := by
    unfold shannonEnt
    simp only [neg_eq_zero]
    refine Finset.sum_eq_zero fun W _ => ?_
    dsimp [fFull]
    split_ifs <;> simp
  have hfFull_F : freeEnergyFunc d L U T μ μh fFull = -μh * ((L ^ d : ℕ) : ℝ) := by
    unfold freeEnergyFunc
    have hcard : ((Finset.univ : Finset (Torus d L)).card : ℝ) = ((L ^ d : ℕ) : ℝ) := by
      simp [Torus]
    rw [hshannon_fFull, mul_zero, sub_zero]
    simp [fFull, helec_zero, htrBinEnt_zero, hcard]
  have hfFull_Fh : restrictedFh d L U T μ μh b s fFull / ((L ^ d : ℕ) : ℝ) ≤ -μh := by
    unfold restrictedFh
    rw [hfFull_F, hfFull_g]
    have hb : 1 - 3 * b - 1 ≤ 0 := by linarith
    rw [max_eq_left hb, mul_zero, add_zero, mul_div_cancel_right₀ _ hN0]
  have h_bddE : BddBelow {v : ℝ | ∃ f : State d L U,
      v = restrictedFe d L U T μ μh b s f / ((L ^ d : ℕ) : ℝ)} := by
    refine ⟨-finitePressure d L U T μ μh, ?_⟩
    rintro v ⟨f, rfl⟩
    have h1 := freeEnergyFunc_ge_neg_finitePressure hL U T hT μ μh f
    have h2 : freeEnergyFunc d L U T μ μh f ≤ restrictedFe d L U T μ μh b s f := by
      unfold restrictedFe
      have : (0 : ℝ) ≤ (((L ^ d : ℕ) : ℝ) / (s : ℝ)) * max 0 (heavyDensityFinite f - 3 * b) := by
        positivity
      linarith
    rw [le_div_iff₀ hN_pos]
    linarith
  have h_bddH : BddBelow {v : ℝ | ∃ f : State d L U,
      v = restrictedFh d L U T μ μh b s f / ((L ^ d : ℕ) : ℝ)} := by
    refine ⟨-finitePressure d L U T μ μh, ?_⟩
    rintro v ⟨f, rfl⟩
    have h1 := freeEnergyFunc_ge_neg_finitePressure hL U T hT μ μh f
    have h2 : freeEnergyFunc d L U T μ μh f ≤ restrictedFh d L U T μ μh b s f := by
      unfold restrictedFh
      have : (0 : ℝ) ≤ (((L ^ d : ℕ) : ℝ) / (s : ℝ)) * max 0 (1 - 3 * b - heavyDensityFinite f) := by
        positivity
      linarith
    rw [le_div_iff₀ hN_pos]
    linarith
  have h_neE : ({v : ℝ | ∃ f : State d L U,
      v = restrictedFe d L U T μ μh b s f / ((L ^ d : ℕ) : ℝ)}).Nonempty :=
    ⟨_, fFull, rfl⟩
  have h_neH : ({v : ℝ | ∃ f : State d L U,
      v = restrictedFh d L U T μ μh b s f / ((L ^ d : ℕ) : ℝ)}).Nonempty :=
    ⟨_, fFull, rfl⟩
  refine ⟨le_trans (csInf_le h_bddH ⟨fFull, rfl⟩) hfFull_Fh, ?_, ?_⟩
  · obtain ⟨v, ⟨Φe, rfl⟩, hv⟩ := exists_lt_of_csInf_lt h_neE
      (lt_add_of_pos_right (phiE d L U T μ μh b s) hδ)
    exact ⟨Φe, le_of_lt hv⟩
  · obtain ⟨v, ⟨Φh, rfl⟩, hv⟩ := exists_lt_of_csInf_lt h_neH
      (lt_add_of_pos_right (phiH d L U T μ μh b s) hδ)
    exact ⟨Φh, le_of_lt hv⟩

/-- Helper deducing `IsTransitionPoint` from two equilibrium states with heavy densities
    `≤ ν` and `≥ 1 - ν` (`ν ≤ 1 / 4`) and `|μh_star - p_0(μ)| ≤ ν`. -/
private theorem isTransitionPoint_of_two_equilibria {d : ℕ} (hd : 1 ≤ d)
    {U : Repulsion} {T : ℝ} (hT : 0 < T)
    (sys : InfiniteSystemInput d U T hT) (μ ν μh_star : ℝ)
    (hν : ν ≤ 1 / 4) (hμh : |μh_star - freePressureZero d μ| ≤ ν)
    (ωe ωh : sys.InfState)
    (heqe : IsEquilibrium sys μ μh_star ωe)
    (heqh : IsEquilibrium sys μ μh_star ωh)
    (hde : sys.heavyDensity ωe ≤ ν)
    (hdh : 1 - ν ≤ sys.heavyDensity ωh) :
    IsTransitionPoint d U T μ ν μh_star := by
  have hsub_e := equilibrium_isSubgrad2 hd hT sys μ μh_star ωe heqe
  have hsub_h := equilibrium_isSubgrad2 hd hT sys μ μh_star ωh heqh
  have h1d_e : ∀ x : ℝ,
      pressure d U T μ μh_star + sys.heavyDensity ωe * (x - μh_star) ≤ pressure d U T μ x := by
    intro x
    have := hsub_e (μ, x)
    dsimp at this
    linarith
  have h1d_h : ∀ x : ℝ,
      pressure d U T μ μh_star + sys.heavyDensity ωh * (x - μh_star) ≤ pressure d U T μ x := by
    intro x
    have := hsub_h (μ, x)
    dsimp at this
    linarith
  refine ⟨hμh, ?_, ?_, ?_⟩
  · intro hdiff
    have hd_at := hdiff.hasDerivAt
    -- For any 1D subgradient slope g, HasDerivAt f f' x implies g = f'!
    have hslope_eq : ∀ g : ℝ,
        (∀ x : ℝ, pressure d U T μ μh_star + g * (x - μh_star) ≤ pressure d U T μ x) →
        g = deriv (fun x => pressure d U T μ x) μh_star := by
      intro g hg
      have hpos : g ≤ deriv (fun x => pressure d U T μ x) μh_star := by
        have hlim : Filter.Tendsto
            (fun t : ℝ => (pressure d U T μ (μh_star + t) - pressure d U T μ μh_star) / t)
            (nhdsWithin 0 (Set.Ioi 0))
            (nhds (deriv (fun x => pressure d U T μ x) μh_star)) := by
          have h1 := hd_at.tendsto_slope_zero_right
          simpa [smul_eq_mul, div_eq_inv_mul] using h1
        have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
            g ≤ (pressure d U T μ (μh_star + t) - pressure d U T μ μh_star) / t := by
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          rw [le_div_iff₀ ht]
          have := hg (μh_star + t)
          linarith
        exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev
      have hneg : deriv (fun x => pressure d U T μ x) μh_star ≤ g := by
        have hlim : Filter.Tendsto
            (fun t : ℝ => (pressure d U T μ (μh_star + t) - pressure d U T μ μh_star) / t)
            (nhdsWithin 0 (Set.Iio 0))
            (nhds (deriv (fun x => pressure d U T μ x) μh_star)) := by
          have h1 := hd_at.tendsto_slope_zero_left
          simpa [smul_eq_mul, div_eq_inv_mul] using h1
        have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Iio 0),
            (pressure d U T μ (μh_star + t) - pressure d U T μ μh_star) / t ≤ g := by
          filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
          rw [div_le_iff_of_neg ht]
          have := hg (μh_star + t)
          linarith
        exact le_of_tendsto_of_tendsto hlim tendsto_const_nhds hev
      linarith
    have he := hslope_eq (sys.heavyDensity ωe) h1d_e
    have hh := hslope_eq (sys.heavyDensity ωh) h1d_h
    linarith
  · intro μh hlt r_h hrh
    have h1 := hrh μh_star
    have h2 := h1d_e μh
    have hdiff_pos : 0 < μh_star - μh := sub_pos.mpr hlt
    have hmul : r_h * (μh_star - μh) ≤ sys.heavyDensity ωe * (μh_star - μh) := by
      linarith
    have hle : r_h ≤ sys.heavyDensity ωe := le_of_mul_le_mul_right hmul hdiff_pos
    exact le_trans hle hde
  · intro μh hgt r_h hrh
    have h1 := hrh μh_star
    have h2 := h1d_h μh
    have hdiff_pos : 0 < μh - μh_star := sub_pos.mpr hgt
    have hmul : sys.heavyDensity ωh * (μh - μh_star) ≤ r_h * (μh - μh_star) := by
      linarith
    have hle : sys.heavyDensity ωh ≤ r_h := le_of_mul_le_mul_right hmul hdiff_pos
    exact le_trans hdh hle

set_option maxHeartbeats 800000 in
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
                  (sys U T hT).elecDensity ωh ≤ ν) := by
  obtain ⟨b_star, U₀_prop, hb_star_pos, _hb_star_le, hU₀_prop_pos, h_prop⟩ :=
    proposition_3_2 d hd K hK_comp hK_sub hEnt
  obtain ⟨c_star_ap, U_ap, C_ap, hc_star_ap_pos, _hU_ap_pos, hC_ap_pos, h_apriori⟩ :=
    apriori_freeEnergy_lower d hd K hK_comp hK_sub
  obtain ⟨U₁, _hU₁_pos, h_lem33⟩ := lemma_3_3 d hd K hK_comp hK_sub hConv sys
  refine ⟨max U₀_prop (max U_ap U₁), lt_max_of_lt_left hU₀_prop_pos, ?_⟩
  intro ν hν_pos hν_le
  let b : ℝ := min b_star (ν / 16)
  have hb_pos : 0 < b := lt_min hb_star_pos (by linarith)
  have hb_le_star : b ≤ b_star := min_le_left _ _
  have hb_le_ν16 : b ≤ ν / 16 := min_le_right _ _
  obtain ⟨s, η₀, hs1, hη₀_pos, hη₀_le, h_prop_b⟩ := h_prop b hb_pos hb_le_star
  let η : ℝ := min η₀ (ν / 2)
  have hη_pos : 0 < η := lt_min hη₀_pos (by linarith)
  have hη_le_η₀ : η ≤ η₀ := min_le_left _ _
  have hη_le_ν2 : η ≤ ν / 2 := min_le_right _ _
  have hη_le_bs : η ≤ b / (4 * (s : ℝ)) := le_trans hη_le_η₀ hη₀_le
  obtain ⟨T₁, hT₁_pos, h_lem33_ν⟩ := h_lem33 (ν / 2) (by linarith)
  let T₀ : ℝ := min (η / 8) T₁
  have hT₀_pos : 0 < T₀ := lt_min (by linarith) hT₁_pos
  refine ⟨T₀, hT₀_pos, ?_⟩
  intro μ hμ U hU T hT hT_le
  have hU_ge_prop : U.ge U₀_prop := by
    cases U with
    | finite u => exact le_trans (le_max_left _ _) hU
    | infinite => trivial
  have hU_ge_ap : U.ge U_ap := by
    cases U with
    | finite u => exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hU
    | infinite => trivial
  have hU_ge_U1 : U.ge U₁ := by
    cases U with
    | finite u => exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hU
    | infinite => trivial
  have hT_le_η8 : T ≤ η / 8 := le_trans hT_le (min_le_left _ _)
  have hT_le_T1 : T ≤ T₁ := le_trans hT_le (min_le_right _ _)
  obtain ⟨Lseq, hL3, μseq, err, hLtop, herr, hseq⟩ :=
    h_prop_b η hη_pos hη_le_η₀ μ hμ U hU_ge_prop T hT hT_le_η8
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsη : (s : ℝ) * η ≤ b / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hη_le_bs (le_of_lt hs_pos)
    have hs0 : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
    have h2 : (s : ℝ) * (b / (4 * (s : ℝ))) = b / 4 := by field_simp
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  -- Construct translation-averaged approximate minimizers along Lseq
  let δseq : ℕ → ℝ := fun n => min η (1 / ((n : ℝ) + 1))
  have hδ_pos : ∀ n, 0 < δseq n := fun n => lt_min hη_pos (by positivity)
  have h_states : ∀ n : ℕ,
      letI : NeZero (Lseq n) := neZeroOfThreeLe (hL3 n)
      ∃ (fe fh : State d (Lseq n) U),
        (∀ (t : Torus d (Lseq n)) (W : Finset (Torus d (Lseq n))),
          fe.heavyLaw (W.image (· + t)) = fe.heavyLaw W) ∧
        (∀ (t : Torus d (Lseq n)) (W : Finset (Torus d (Lseq n))),
          fh.heavyLaw (W.image (· + t)) = fh.heavyLaw W) ∧
        freeEnergyFunc d (Lseq n) U T μ (μseq n) fe / (((Lseq n) ^ d : ℕ) : ℝ) ≤
          -finitePressure d (Lseq n) U T μ (μseq n) + err n + δseq n ∧
        freeEnergyFunc d (Lseq n) U T μ (μseq n) fh / (((Lseq n) ^ d : ℕ) : ℝ) ≤
          -finitePressure d (Lseq n) U T μ (μseq n) + err n + δseq n ∧
        (C_ap / (Lseq n : ℝ) ≤ η → heavyDensityFinite fe ≤ ν / 2) ∧
        (C_ap / (Lseq n : ℝ) ≤ η → 1 - ν / 2 ≤ heavyDensityFinite fh) := by
    intro n
    letI : NeZero (Lseq n) := neZeroOfThreeLe (hL3 n)
    have hN_pos : (0 : ℝ) < (((Lseq n) ^ d : ℕ) : ℝ) := by
      rw [Nat.cast_pow]
      exact pow_pos (Nat.cast_pos.mpr (by have := hL3 n; omega)) d
    obtain ⟨hμn, hphi_eq, hphi_le_fp⟩ := hseq n
    obtain ⟨hphiH_le, ⟨Φe0, hΦe0⟩, ⟨Φh0, hΦh0⟩⟩ :=
      exists_phi_approx_minimizers (hL3 n) U T μ (μseq n) b hT (le_of_lt hb_pos) s hs1 (δseq n) (hδ_pos n)
    obtain ⟨fe, hfe_g, hfe_F, hfe_inv⟩ :=
      exists_translation_avg_state (hL3 n) hEnt U T hT μ (μseq n) Φe0
    obtain ⟨fh, hfh_g, hfh_F, hfh_inv⟩ :=
      exists_translation_avg_state (hL3 n) hEnt U T hT μ (μseq n) Φh0
    have h_ap_div : ∀ f0 : State d (Lseq n) U,
        -freePressureZero d μ - η - 2 * T * Real.log 2 - C_ap / (Lseq n : ℝ) ≤
          freeEnergyFunc d (Lseq n) U T μ (μseq n) f0 / (((Lseq n) ^ d : ℕ) : ℝ) := by
      intro f0
      have hap := h_apriori μ hμ (μseq n) U hU_ge_ap T hT (Lseq n) (hL3 n) f0
      dsimp only at hap
      have hbdr0 : (0 : ℝ) ≤ (1 / 2 : ℝ) * c_star_ap *
          (∑ W : Finset (Torus d (Lseq n)), f0.heavyLaw W * (bdryCard W : ℝ)) := by
        apply mul_nonneg (by positivity)
        exact Finset.sum_nonneg fun W _ => mul_nonneg (f0.heavyLaw_nonneg W) (Nat.cast_nonneg _)
      have hap_no_u : -freePressureZero d μ * (1 - heavyDensityFinite f0) * (((Lseq n) ^ d : ℕ) : ℝ) -
          (μseq n) * heavyDensityFinite f0 * (((Lseq n) ^ d : ℕ) : ℝ) +
          (1 / 2 : ℝ) * c_star_ap *
            (∑ W : Finset (Torus d (Lseq n)), f0.heavyLaw W * (bdryCard W : ℝ)) -
          2 * T * Real.log 2 * (((Lseq n) ^ d : ℕ) : ℝ) -
          C_ap * (((Lseq n) ^ (d - 1) : ℕ) : ℝ) ≤
          freeEnergyFunc d (Lseq n) U T μ (μseq n) f0 := by
        have hpos_dm : ∀ (W : Finset (Torus d (Lseq n))) (x : Torus d (Lseq n)),
            0 ≤ (f0.dm W x x).re := by
          intro W x
          have hdiag : (0 : ℂ) ≤ f0.dm W x x := (f0.dm_admissible W).1.1.diag_nonneg
          simpa using (Complex.le_def.mp hdiag).1
        have hsum_dm : 0 ≤ ∑ W : Finset (Torus d (Lseq n)), f0.heavyLaw W *
            ∑ x ∈ W, (f0.dm W x x).re :=
          Finset.sum_nonneg fun W _ => mul_nonneg (f0.heavyLaw_nonneg W)
            (Finset.sum_nonneg fun x _ => hpos_dm W x)
        revert hap hU_ge_prop
        cases U with
        | infinite =>
          intro _ hap_inf
          dsimp only at hap_inf
          linarith
        | finite u =>
          intro hge hap_fin
          dsimp only at hap_fin
          have hu_pos : 0 < u := lt_of_lt_of_le hU₀_prop_pos hge
          have huPen : 0 ≤ (u / 2) * ∑ W : Finset (Torus d (Lseq n)), f0.heavyLaw W *
              ∑ x ∈ W, (f0.dm W x x).re := mul_nonneg (by linarith) hsum_dm
          linarith
      have hg_mem := heavyDensityFinite_mem f0
      have h_lin : (-freePressureZero d μ - η) * (((Lseq n) ^ d : ℕ) : ℝ) ≤
          -freePressureZero d μ * (1 - heavyDensityFinite f0) * (((Lseq n) ^ d : ℕ) : ℝ) -
            (μseq n) * heavyDensityFinite f0 * (((Lseq n) ^ d : ℕ) : ℝ) := by
        have h1 : -freePressureZero d μ - η ≤
            -freePressureZero d μ * (1 - heavyDensityFinite f0) -
              (μseq n) * heavyDensityFinite f0 := by
          have habs := abs_le.mp hμn
          nlinarith [hg_mem.1, hg_mem.2, habs.1, habs.2]
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hN_pos)
        linarith
      have h_pow_eq : (((Lseq n) ^ d : ℕ) : ℝ) =
          (((Lseq n) ^ (d - 1) : ℕ) : ℝ) * (Lseq n : ℝ) := by
        have hd_eq : d - 1 + 1 = d := Nat.sub_add_cancel (by omega)
        conv_lhs => rw [← hd_eq, pow_succ, Nat.cast_mul]
      have hL0 : (Lseq n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hL3 n; omega)
      have h_Cap : (C_ap / (Lseq n : ℝ)) * (((Lseq n) ^ d : ℕ) : ℝ) =
          C_ap * (((Lseq n) ^ (d - 1) : ℕ) : ℝ) := by
        rw [h_pow_eq]
        field_simp
      rw [le_div_iff₀ hN_pos]
      linarith
    have hfe_F_bound :
        freeEnergyFunc d (Lseq n) U T μ (μseq n) fe / (((Lseq n) ^ d : ℕ) : ℝ) ≤
          -finitePressure d (Lseq n) U T μ (μseq n) + err n + δseq n := by
      have hpen0 : (0 : ℝ) ≤ ((((Lseq n) ^ d : ℕ) : ℝ) / (s : ℝ)) *
          max 0 (heavyDensityFinite Φe0 - 3 * b) := by positivity
      have h1 : freeEnergyFunc d (Lseq n) U T μ (μseq n) fe ≤
          restrictedFe d (Lseq n) U T μ (μseq n) b s Φe0 := by
        unfold restrictedFe
        linarith
      have h2 : freeEnergyFunc d (Lseq n) U T μ (μseq n) fe / (((Lseq n) ^ d : ℕ) : ℝ) ≤
          restrictedFe d (Lseq n) U T μ (μseq n) b s Φe0 / (((Lseq n) ^ d : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right h1 (le_of_lt hN_pos)
      linarith
    have hfh_F_bound :
        freeEnergyFunc d (Lseq n) U T μ (μseq n) fh / (((Lseq n) ^ d : ℕ) : ℝ) ≤
          -finitePressure d (Lseq n) U T μ (μseq n) + err n + δseq n := by
      have hpen0 : (0 : ℝ) ≤ ((((Lseq n) ^ d : ℕ) : ℝ) / (s : ℝ)) *
          max 0 (1 - 3 * b - heavyDensityFinite Φh0) := by positivity
      have h1 : freeEnergyFunc d (Lseq n) U T μ (μseq n) fh ≤
          restrictedFh d (Lseq n) U T μ (μseq n) b s Φh0 := by
        unfold restrictedFh
        linarith
      have h2 : freeEnergyFunc d (Lseq n) U T μ (μseq n) fh / (((Lseq n) ^ d : ℕ) : ℝ) ≤
          restrictedFh d (Lseq n) U T μ (μseq n) b s Φh0 / (((Lseq n) ^ d : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right h1 (le_of_lt hN_pos)
      linarith
    refine ⟨fe, fh, hfe_inv, hfh_inv, hfe_F_bound, hfh_F_bound, ?_, ?_⟩
    · intro hCap_le
      rw [hfe_g]
      have hap_e := h_ap_div Φe0
      have h_res_split : restrictedFe d (Lseq n) U T μ (μseq n) b s Φe0 /
          (((Lseq n) ^ d : ℕ) : ℝ) =
          freeEnergyFunc d (Lseq n) U T μ (μseq n) Φe0 / (((Lseq n) ^ d : ℕ) : ℝ) +
            max 0 (heavyDensityFinite Φe0 - 3 * b) / (s : ℝ) := by
        unfold restrictedFe
        have hN0 : (((Lseq n) ^ d : ℕ) : ℝ) ≠ 0 := ne_of_gt hN_pos
        have hs0 : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
        field_simp
      have hphiE_le : phiE d (Lseq n) U T μ (μseq n) b s ≤ -freePressureZero d μ + η := by
        have habs := abs_le.mp hμn
        linarith
      have hδ_le_η : δseq n ≤ η := min_le_left _ _
      have h2T : 2 * T * Real.log 2 ≤ η / 4 := by
        have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        nlinarith
      have h_pen : max 0 (heavyDensityFinite Φe0 - 3 * b) / (s : ℝ) ≤ 5 * η := by
        linarith
      have h_pen_mul : heavyDensityFinite Φe0 - 3 * b ≤ 5 * ((s : ℝ) * η) := by
        have h1 : max 0 (heavyDensityFinite Φe0 - 3 * b) ≤ (s : ℝ) * (5 * η) := by
          rw [div_le_iff₀ hs_pos] at h_pen
          linarith
        exact le_trans (le_max_right _ _) (by linarith)
      linarith
    · intro hCap_le
      rw [hfh_g]
      have hap_h := h_ap_div Φh0
      have h_res_split : restrictedFh d (Lseq n) U T μ (μseq n) b s Φh0 /
          (((Lseq n) ^ d : ℕ) : ℝ) =
          freeEnergyFunc d (Lseq n) U T μ (μseq n) Φh0 / (((Lseq n) ^ d : ℕ) : ℝ) +
            max 0 (1 - 3 * b - heavyDensityFinite Φh0) / (s : ℝ) := by
        unfold restrictedFh
        have hN0 : (((Lseq n) ^ d : ℕ) : ℝ) ≠ 0 := ne_of_gt hN_pos
        have hs0 : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
        field_simp
      have hphiH_le' : phiH d (Lseq n) U T μ (μseq n) b s ≤ -freePressureZero d μ + η := by
        have habs := abs_le.mp hμn
        linarith
      have hδ_le_η : δseq n ≤ η := min_le_left _ _
      have h2T : 2 * T * Real.log 2 ≤ η / 4 := by
        have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        nlinarith
      have h_pen : max 0 (1 - 3 * b - heavyDensityFinite Φh0) / (s : ℝ) ≤ 5 * η := by
        linarith
      have h_pen_mul : 1 - 3 * b - heavyDensityFinite Φh0 ≤ 5 * ((s : ℝ) * η) := by
        have h1 : max 0 (1 - 3 * b - heavyDensityFinite Φh0) ≤ (s : ℝ) * (5 * η) := by
          rw [div_le_iff₀ hs_pos] at h_pen
          linarith
        exact le_trans (le_max_right _ _) (by linarith)
      linarith
  let feseq : ∀ n, letI : NeZero (Lseq n) := neZeroOfThreeLe (hL3 n); State d (Lseq n) U :=
    fun n => Classical.choose (h_states n)
  let fhseq : ∀ n, letI : NeZero (Lseq n) := neZeroOfThreeLe (hL3 n); State d (Lseq n) U :=
    fun n => Classical.choose (Classical.choose_spec (h_states n))
  have hf_spec : ∀ n : ℕ,
      letI : NeZero (Lseq n) := neZeroOfThreeLe (hL3 n)
      (∀ (t : Torus d (Lseq n)) (W : Finset (Torus d (Lseq n))),
        (feseq n).heavyLaw (W.image (· + t)) = (feseq n).heavyLaw W) ∧
      (∀ (t : Torus d (Lseq n)) (W : Finset (Torus d (Lseq n))),
        (fhseq n).heavyLaw (W.image (· + t)) = (fhseq n).heavyLaw W) ∧
      freeEnergyFunc d (Lseq n) U T μ (μseq n) (feseq n) / (((Lseq n) ^ d : ℕ) : ℝ) ≤
        -finitePressure d (Lseq n) U T μ (μseq n) + err n + δseq n ∧
      freeEnergyFunc d (Lseq n) U T μ (μseq n) (fhseq n) / (((Lseq n) ^ d : ℕ) : ℝ) ≤
        -finitePressure d (Lseq n) U T μ (μseq n) + err n + δseq n ∧
      (C_ap / (Lseq n : ℝ) ≤ η → heavyDensityFinite (feseq n) ≤ ν / 2) ∧
      (C_ap / (Lseq n : ℝ) ≤ η → 1 - ν / 2 ≤ heavyDensityFinite (fhseq n)) :=
    fun n => Classical.choose_spec (Classical.choose_spec (h_states n))
  -- Extract convergent subsequence of μseq in [p_0 - η, p_0 + η]
  have hμseq_mem : ∀ n, μseq n ∈ Set.Icc (freePressureZero d μ - η) (freePressureZero d μ + η) := by
    intro n
    have habs := abs_le.mp (hseq n).1
    exact ⟨by linarith, by linarith⟩
  obtain ⟨μh_star, hμh_mem, sub₀, hsub₀_mono, hμsub_lim⟩ :=
    isCompact_Icc.tendsto_subseq hμseq_mem
  have hμh_star_bound : |μh_star - freePressureZero d μ| ≤ ν := by
    rw [abs_le]
    exact ⟨by linarith [hμh_mem.1], by linarith [hμh_mem.2]⟩
  let Lseq₀ : ℕ → ℕ := Lseq ∘ sub₀
  have hL3_0 : ∀ n, 3 ≤ Lseq₀ n := fun n => hL3 (sub₀ n)
  have hLtop_0 : Filter.Tendsto Lseq₀ Filter.atTop Filter.atTop :=
    hLtop.comp hsub₀_mono.tendsto_atTop
  have hCap_ev : ∀ᶠ n : ℕ in Filter.atTop, C_ap / (Lseq n : ℝ) ≤ η := by
    have hlim : Filter.Tendsto (fun n : ℕ => C_ap / (Lseq n : ℝ)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hLtop).const_mul C_ap
    filter_upwards [hlim.eventually (ge_mem_nhds hη_pos)] with n hn
    exact hn
  have hδ_lim : Filter.Tendsto δseq Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => le_of_lt (hδ_pos n)) (fun n => min_le_right _ _) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  -- Extract infinite-volume electron-rich state ωe
  obtain ⟨sube, ωe, hsube_mono, hωe_g_lim, _hωe_e_lim, _hωe_pair, hωe_lsc⟩ :=
    (sys U T hT).extract_limit Lseq₀ hL3_0 hLtop_0
      (fun n => feseq (sub₀ n))
      (fun n => (hf_spec (sub₀ n)).1)
  -- Extract infinite-volume heavy-rich state ωh
  obtain ⟨subh, ωh, hsubh_mono, hωh_g_lim, _hωh_e_lim, _hωh_pair, hωh_lsc⟩ :=
    (sys U T hT).extract_limit Lseq₀ hL3_0 hLtop_0
      (fun n => fhseq (sub₀ n))
      (fun n => (hf_spec (sub₀ n)).2.1)
  -- Density bounds in the limit
  have hωe_heavy : (sys U T hT).heavyDensity ωe ≤ ν / 2 := by
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        letI : NeZero (Lseq (sub₀ (sube n))) := neZeroOfThreeLe (hL3 (sub₀ (sube n)));
        heavyDensityFinite (feseq (sub₀ (sube n))) ≤ ν / 2 := by
      filter_upwards [(hsub₀_mono.comp hsube_mono).tendsto_atTop.eventually hCap_ev] with n hn
      exact (hf_spec (sub₀ (sube n))).2.2.2.2.1 hn
    exact le_of_tendsto hωe_g_lim hev
  have hωh_heavy : 1 - ν / 2 ≤ (sys U T hT).heavyDensity ωh := by
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        letI : NeZero (Lseq (sub₀ (subh n))) := neZeroOfThreeLe (hL3 (sub₀ (subh n)));
        1 - ν / 2 ≤ heavyDensityFinite (fhseq (sub₀ (subh n))) := by
      filter_upwards [(hsub₀_mono.comp hsubh_mono).tendsto_atTop.eventually hCap_ev] with n hn
      exact (hf_spec (sub₀ (subh n))).2.2.2.2.2 hn
    exact ge_of_tendsto hωh_g_lim hev
  -- Equilibrium property for ωe and ωh
  have h_upper_lim : ∀ (sub : ℕ → ℕ), StrictMono sub →
      ∀ (fsub : ∀ n, letI : NeZero (Lseq₀ (sub n)) := neZeroOfThreeLe (hL3_0 (sub n));
        State d (Lseq₀ (sub n)) U),
      (∀ n,
        letI : NeZero (Lseq₀ (sub n)) := neZeroOfThreeLe (hL3_0 (sub n))
        freeEnergyFunc d (Lseq₀ (sub n)) U T μ (μseq (sub₀ (sub n))) (fsub n) /
          (((Lseq₀ (sub n)) ^ d : ℕ) : ℝ) ≤
        -finitePressure d (Lseq₀ (sub n)) U T μ (μseq (sub₀ (sub n))) +
          err (sub₀ (sub n)) + δseq (sub₀ (sub n))) →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in Filter.atTop,
          letI : NeZero (Lseq₀ (sub n)) := neZeroOfThreeLe (hL3_0 (sub n))
          freeEnergyFunc d (Lseq₀ (sub n)) U T μ μh_star (fsub n) /
            (((Lseq₀ (sub n)) ^ d : ℕ) : ℝ) ≤ -pressure d U T μ μh_star + ε := by
    intro sub hsub_mono fsub hf_ub ε hε
    have h_fp_lim := finitePressure_tendsto_along hT (sys U T hT) μ μh_star
      (Lseq₀ ∘ sub) (fun n => hL3_0 (sub n)) (hLtop_0.comp hsub_mono.tendsto_atTop)
      (μseq ∘ sub₀ ∘ sub) (hμsub_lim.comp hsub_mono.tendsto_atTop)
    have h_err_lim := herr.comp (hsub₀_mono.comp hsub_mono).tendsto_atTop
    have h_δ_sub := hδ_lim.comp (hsub₀_mono.comp hsub_mono).tendsto_atTop
    have h_diff_mu := (hμsub_lim.comp hsub_mono.tendsto_atTop).sub_const μh_star
    have h_abs_mu : Filter.Tendsto (fun n => |μseq (sub₀ (sub n)) - μh_star|)
        Filter.atTop (nhds 0) := by
      simpa using h_diff_mu.abs
    have h_rhs_lim : Filter.Tendsto
        (fun n : ℕ =>
          letI : NeZero (Lseq₀ (sub n)) := neZeroOfThreeLe (hL3_0 (sub n));
          -finitePressure d (Lseq₀ (sub n)) U T μ (μseq (sub₀ (sub n))) +
            err (sub₀ (sub n)) + δseq (sub₀ (sub n)) + |μseq (sub₀ (sub n)) - μh_star|)
        Filter.atTop (nhds (-pressure d U T μ μh_star)) := by
      simpa using ((h_fp_lim.neg.add h_err_lim).add h_δ_sub).add h_abs_mu
    filter_upwards [h_rhs_lim.eventually (gt_mem_nhds (show
      -pressure d U T μ μh_star < -pressure d U T μ μh_star + ε by linarith))] with n hn
    letI : NeZero (Lseq₀ (sub n)) := neZeroOfThreeLe (hL3_0 (sub n))
    have hN_pos : (0 : ℝ) < (((Lseq₀ (sub n)) ^ d : ℕ) : ℝ) := by
      rw [Nat.cast_pow]
      exact pow_pos (Nat.cast_pos.mpr (by have := hL3_0 (sub n); omega)) d
    have hsub_eq := freeEnergyFunc_sub_muh U T μ μh_star (μseq (sub₀ (sub n))) (fsub n)
    have hN0 : (((Lseq₀ (sub n)) ^ d : ℕ) : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hdiv_diff : freeEnergyFunc d (Lseq₀ (sub n)) U T μ μh_star (fsub n) /
          (((Lseq₀ (sub n)) ^ d : ℕ) : ℝ) -
        freeEnergyFunc d (Lseq₀ (sub n)) U T μ (μseq (sub₀ (sub n))) (fsub n) /
          (((Lseq₀ (sub n)) ^ d : ℕ) : ℝ) =
        -(μh_star - μseq (sub₀ (sub n))) * heavyDensityFinite (fsub n) := by
      rw [← sub_div, hsub_eq]
      field_simp
    have hg_mem := heavyDensityFinite_mem (fsub n)
    have hshift : -(μh_star - μseq (sub₀ (sub n))) * heavyDensityFinite (fsub n) ≤
        |μseq (sub₀ (sub n)) - μh_star| := by
      calc -(μh_star - μseq (sub₀ (sub n))) * heavyDensityFinite (fsub n)
          = (μseq (sub₀ (sub n)) - μh_star) * heavyDensityFinite (fsub n) := by ring
        _ ≤ |μseq (sub₀ (sub n)) - μh_star| * heavyDensityFinite (fsub n) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hg_mem.1
        _ ≤ |μseq (sub₀ (sub n)) - μh_star| * 1 :=
          mul_le_mul_of_nonneg_left hg_mem.2 (abs_nonneg _)
        _ = |μseq (sub₀ (sub n)) - μh_star| := mul_one _
    have hub := hf_ub n
    linarith
  have heq_e : IsEquilibrium (sys U T hT) μ μh_star ωe := by
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      exact hωe_lsc μ μh_star (-pressure d U T μ μh_star + ε)
        (h_upper_lim sube hsube_mono (fun n => feseq (sub₀ (sube n)))
          (fun n => (hf_spec (sub₀ (sube n))).2.2.1) ε hε)
    · exact universal_inf_variational_lower hT (sys U T hT) ωe μ μh_star
  have heq_h : IsEquilibrium (sys U T hT) μ μh_star ωh := by
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      exact hωh_lsc μ μh_star (-pressure d U T μ μh_star + ε)
        (h_upper_lim subh hsubh_mono (fun n => fhseq (sub₀ (subh n)))
          (fun n => (hf_spec (sub₀ (subh n))).2.2.2.1) ε hε)
    · exact universal_inf_variational_lower hT (sys U T hT) ωh μ μh_star
  -- Electron density bounds via Lemma 3.3(b)
  have hd1 : 1 ≤ d := by omega
  have hsubgrad_e := equilibrium_isSubgrad2 hd1 hT (sys U T hT) μ μh_star ωe heq_e
  have hsubgrad_h := equilibrium_isSubgrad2 hd1 hT (sys U T hT) μ μh_star ωh heq_h
  have h33 := (h_lem33_ν μ hμ μh_star U hU_ge_U1 T hT hT_le_T1).2
  have h33_e := h33 ((sys U T hT).elecDensity ωe) ((sys U T hT).heavyDensity ωe) hsubgrad_e
  have h33_h := h33 ((sys U T hT).elecDensity ωh) ((sys U T hT).heavyDensity ωh) hsubgrad_h
  have hn_mem : freeDensity d μ ∈ Set.Ioo (0 : ℝ) 1 :=
    (free_band_properties d hd).2.2.1 μ (hK_sub hμ)
  have hωe_g_mem := (sys U T hT).heavyDensity_mem ωe
  have hωh_g_mem := (sys U T hT).heavyDensity_mem ωh
  have hωe_elec : |(sys U T hT).elecDensity ωe - freeDensity d μ| ≤ ν := by
    have h1 : (sys U T hT).heavyDensity ωe * freeDensity d μ ≤ ν / 2 := by
      nlinarith [hωe_heavy, hn_mem.1, hn_mem.2, hωe_g_mem.1]
    have h0 : 0 ≤ (sys U T hT).heavyDensity ωe * freeDensity d μ :=
      mul_nonneg hωe_g_mem.1 (le_of_lt hn_mem.1)
    have habs := abs_le.mp h33_e
    rw [abs_le]
    constructor <;> linarith
  have hωh_elec : (sys U T hT).elecDensity ωh ≤ ν := by
    have h1 : (1 - (sys U T hT).heavyDensity ωh) * freeDensity d μ ≤ ν / 2 := by
      nlinarith [hωh_heavy, hn_mem.1, hn_mem.2, hωh_g_mem.2]
    have habs := abs_le.mp h33_h
    linarith
  have hωe_heavy_ν : (sys U T hT).heavyDensity ωe ≤ ν := by linarith
  have hωh_heavy_ν : 1 - ν ≤ (sys U T hT).heavyDensity ωh := by linarith
  have htrans := isTransitionPoint_of_two_equilibria hd1 hT (sys U T hT) μ ν μh_star
    hν_le hμh_star_bound ωe ωh heq_e heq_h hωe_heavy_ν hωh_heavy_ν
  exact ⟨μh_star, htrans, ωe, ωh, heq_e, heq_h, hωe_heavy_ν, hωe_elec, hωh_heavy_ν, hωh_elec⟩

private theorem pressure_ge_zero_mu_muh {d : ℕ} {U : Repulsion} {T : ℝ} (hT : 0 < T)
    (sys : InfiniteSystemInput d U T hT) (μ μh : ℝ) :
    0 ≤ pressure d U T μ μh ∧ μ ≤ pressure d U T μ μh ∧ μh ≤ pressure d U T μ μh := by
  have hfin : ∀ (L : ℕ) [NeZero L], 3 ≤ L →
      0 ≤ finitePressure d L U T μ μh ∧
      μ ≤ finitePressure d L U T μ μh ∧
      μh ≤ finitePressure d L U T μ μh := by
    intro L _ hL
    have hN_pos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := by
      rw [Nat.cast_pow]; exact pow_pos (Nat.cast_pos.mpr (by omega)) d
    have hcard : ((Finset.univ : Finset (Torus d L)).card : ℝ) = ((L ^ d : ℕ) : ℝ) := by
      simp [Torus]
    have htr0 : trBinEnt (0 : Matrix (Torus d L) (Torus d L) ℂ) = 0 := by
      unfold trBinEnt opBinEnt
      have hH : (0 : Matrix (Torus d L) (Torus d L) ℂ).IsHermitian := Matrix.isHermitian_zero
      have heig : ∀ j : Torus d L, hH.eigenvalues j = 0 := by
        intro j
        have hv := hH.mulVec_eigenvectorBasis j
        rw [Matrix.zero_mulVec] at hv
        have hne : (hH.eigenvectorBasis j : Torus d L → ℂ) ≠ 0 := by
          intro h0
          have hn := hH.eigenvectorBasis.orthonormal.1 j
          have h0' : hH.eigenvectorBasis j = 0 := by ext i; exact congr_fun h0 i
          rw [h0', norm_zero] at hn; norm_num at hn
        have hv' : (hH.eigenvalues j : ℂ) • (hH.eigenvectorBasis j : Torus d L → ℂ) = 0 := by
          simpa [Complex.real_smul] using hv.symm
        rcases smul_eq_zero.mp hv' with hc | hz
        · exact_mod_cast hc
        · exact absurd hz hne
      rw [hH.cfc_eq]
      have hdiag0 : (Matrix.diagonal (fun j => (binEnt (hH.eigenvalues j) : ℂ))) = 0 := by
        ext x y; simp [Matrix.diagonal_apply, heig, binEnt]
      change (((hH.eigenvectorUnitary : Matrix (Torus d L) (Torus d L) ℂ) *
        Matrix.diagonal (fun j => (binEnt (hH.eigenvalues j) : ℂ)) *
        (hH.eigenvectorUnitary : Matrix (Torus d L) (Torus d L) ℂ)ᴴ).trace).re = 0
      rw [hdiag0, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
    have helec0 : ∀ W : Finset (Torus d L),
        elecEnergy U μ W (0 : Matrix (Torus d L) (Torus d L) ℂ) = 0 := by
      intro W; unfold elecEnergy
      rw [mul_zero, Matrix.trace_zero, Complex.zero_re, zero_add]
      cases U <;> simp
    have htr1 : trBinEnt (1 : Matrix (Torus d L) (Torus d L) ℂ) = 0 := by
      unfold trBinEnt opBinEnt
      have hH : (1 : Matrix (Torus d L) (Torus d L) ℂ).IsHermitian := Matrix.isHermitian_one
      have heig : ∀ j : Torus d L, hH.eigenvalues j = 1 := by
        intro j
        have hv := hH.mulVec_eigenvectorBasis j
        rw [Matrix.one_mulVec] at hv
        have hne : (hH.eigenvectorBasis j : Torus d L → ℂ) ≠ 0 := by
          intro h0
          have hn := hH.eigenvectorBasis.orthonormal.1 j
          have h0' : hH.eigenvectorBasis j = 0 := by ext i; exact congr_fun h0 i
          rw [h0', norm_zero] at hn; norm_num at hn
        have hv' : (hH.eigenvectorBasis j : Torus d L → ℂ) =
            (hH.eigenvalues j : ℂ) • (hH.eigenvectorBasis j : Torus d L → ℂ) := by
          simpa [Complex.real_smul] using hv
        have h1 : ((1 : ℂ) - (hH.eigenvalues j : ℂ)) • (hH.eigenvectorBasis j : Torus d L → ℂ) = 0 := by
          rw [sub_smul, one_smul, ← hv', sub_self]
        rcases smul_eq_zero.mp h1 with hc | hz
        · have hc' : (hH.eigenvalues j : ℂ) = 1 := by linear_combination -hc
          exact_mod_cast hc'
        · exact absurd hz hne
      rw [hH.cfc_eq]
      have hdiag0 : (Matrix.diagonal (fun j => (binEnt (hH.eigenvalues j) : ℂ))) = 0 := by
        ext x y; simp [Matrix.diagonal_apply, heig, binEnt]
      change (((hH.eigenvectorUnitary : Matrix (Torus d L) (Torus d L) ℂ) *
        Matrix.diagonal (fun j => (binEnt (hH.eigenvalues j) : ℂ)) *
        (hH.eigenvectorUnitary : Matrix (Torus d L) (Torus d L) ℂ)ᴴ).trace).re = 0
      rw [hdiag0, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
    have hdirac_ent : ∀ W₀ : Finset (Torus d L),
        shannonEnt (fun W : Finset (Torus d L) => if W = W₀ then (1 : ℝ) else 0) = 0 := by
      intro W₀; unfold shannonEnt; simp only [neg_eq_zero]
      refine Finset.sum_eq_zero fun W _ => by split_ifs <;> simp
    have h0 : 0 ≤ finitePressure d L U T μ μh := by
      let f0 : State d L U :=
        { heavyLaw := fun W => if W = ∅ then 1 else 0
          heavyLaw_nonneg := fun W => by split_ifs <;> norm_num
          heavyLaw_sum := by simp
          dm := fun _ => 0
          dm_admissible := fun _ =>
            ⟨⟨Matrix.PosSemidef.zero, by rw [sub_zero]; exact Matrix.PosSemidef.one⟩,
              fun _ _ _ _ => rfl⟩ }
      have hge := freeEnergyFunc_ge_neg_finitePressure hL U T hT μ μh f0
      have hF : freeEnergyFunc d L U T μ μh f0 = 0 := by
        unfold freeEnergyFunc
        rw [hdirac_ent ∅, mul_zero, sub_zero]
        simp [f0, helec0, htr0]
      rw [hF] at hge
      nlinarith
    have hμh : μh ≤ finitePressure d L U T μ μh := by
      let fH : State d L U :=
        { heavyLaw := fun W => if W = Finset.univ then 1 else 0
          heavyLaw_nonneg := fun W => by split_ifs <;> norm_num
          heavyLaw_sum := by simp
          dm := fun _ => 0
          dm_admissible := fun _ =>
            ⟨⟨Matrix.PosSemidef.zero, by rw [sub_zero]; exact Matrix.PosSemidef.one⟩,
              fun _ _ _ _ => rfl⟩ }
      have hge := freeEnergyFunc_ge_neg_finitePressure hL U T hT μ μh fH
      have hF : freeEnergyFunc d L U T μ μh fH = -μh * ((L ^ d : ℕ) : ℝ) := by
        unfold freeEnergyFunc
        rw [hdirac_ent Finset.univ, mul_zero, sub_zero]
        simp [fH, helec0, htr0, hcard]
      rw [hF] at hge
      nlinarith
    have hμ : μ ≤ finitePressure d L U T μ μh := by
      let fE : State d L U :=
        { heavyLaw := fun W => if W = ∅ then 1 else 0
          heavyLaw_nonneg := fun W => by split_ifs <;> norm_num
          heavyLaw_sum := by simp
          dm := fun W => if W = ∅ then 1 else 0
          dm_admissible := fun W => by
            split_ifs with hW
            · subst hW
              refine ⟨⟨Matrix.PosSemidef.one, by rw [sub_self]; exact Matrix.PosSemidef.zero⟩,
                fun _ x hx => by simp at hx⟩
            · exact ⟨⟨Matrix.PosSemidef.zero, by rw [sub_zero]; exact Matrix.PosSemidef.one⟩,
                fun _ _ _ _ => rfl⟩ }
      have hge := freeEnergyFunc_ge_neg_finitePressure hL U T hT μ μh fE
      have hhop_diag : ∀ x : Torus d L, hoppingMatrix d L x x = 0 := by
        intro x; unfold hoppingMatrix
        rw [if_neg]
        rintro ⟨j, _, hj⟩
        have h1ne0 : (1 : ZMod L) ≠ 0 := by
          intro h10
          have hL1 : L = 1 := by
            have := ZMod.charP L
            have h0 : ((1 : ℕ) : ZMod L) = 0 := by simpa using h10
            have hdvd : L ∣ 1 := (ZMod.natCast_eq_zero_iff 1 L).mp h0
            exact Nat.eq_one_of_dvd_one hdvd
          omega
        rcases hj with h1 | h1
        · exact h1ne0 (by linear_combination -h1)
        · exact h1ne0 (by linear_combination -h1)
      have helec1 : elecEnergy U μ ∅ (1 : Matrix (Torus d L) (Torus d L) ℂ) =
          -μ * ((L ^ d : ℕ) : ℝ) := by
        unfold elecEnergy
        rw [Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, smul_eq_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have htrH : (hoppingMatrix d L).trace.re = 0 := by
          simp [Matrix.trace, Matrix.diag_apply, hhop_diag]
        have htrOne : (1 : Matrix (Torus d L) (Torus d L) ℂ).trace.re = ((L ^ d : ℕ) : ℝ) := by
          simp [Matrix.trace, Matrix.diag_apply, Torus]
          norm_cast
        rw [htrH, htrOne]
        cases U <;> simp <;> ring
      have hF : freeEnergyFunc d L U T μ μh fE = -μ * ((L ^ d : ℕ) : ℝ) := by
        unfold freeEnergyFunc
        rw [hdirac_ent ∅, mul_zero, sub_zero]
        simp [fE, helec1, htr1]
      rw [hF] at hge
      nlinarith
    exact ⟨h0, hμ, hμh⟩
  refine ⟨?_, ?_, ?_⟩
  · exact ge_of_tendsto (sys.pressure_tendsto μ μh) (by
      filter_upwards [Filter.eventually_ge_atTop 3] with L hL
      letI : NeZero L := neZeroOfThreeLe hL
      simpa [finitePressureNat, hL] using (hfin L hL).1)
  · exact ge_of_tendsto (sys.pressure_tendsto μ μh) (by
      filter_upwards [Filter.eventually_ge_atTop 3] with L hL
      letI : NeZero L := neZeroOfThreeLe hL
      simpa [finitePressureNat, hL] using (hfin L hL).2.1)
  · exact ge_of_tendsto (sys.pressure_tendsto μ μh) (by
      filter_upwards [Filter.eventually_ge_atTop 3] with L hL
      letI : NeZero L := neZeroOfThreeLe hL
      simpa [finitePressureNat, hL] using (hfin L hL).2.2)

private theorem freePressureZero_le_pressure {d : ℕ} (hd : 2 ≤ d)
    {U : Repulsion} {T : ℝ} (hT : 0 < T)
    (sys : InfiniteSystemInput d U T hT) (μ μh : ℝ) :
    freePressureZero d μ ≤ pressure d U T μ μh := by
  have hIoo : ∀ x ∈ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ)),
      freePressureZero d x ≤ pressure d U T x μh := by
    intro x hx
    have hL_le : ∀ (L : ℕ) [NeZero L], 3 ≤ L →
        freePressureL d L T x ≤ finitePressure d L U T x μh := by
      intro L _ hL
      have hN_pos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := by
        rw [Nat.cast_pow]; exact pow_pos (Nat.cast_pos.mpr (by omega)) d
      obtain ⟨hdm, hdiag⟩ := freeGasDM_diag_identity hL T hT x
      let fG : State d L U :=
        { heavyLaw := fun W => if W = ∅ then 1 else 0
          heavyLaw_nonneg := fun W => by split_ifs <;> norm_num
          heavyLaw_sum := by simp
          dm := fun W => if W = ∅ then freeGasDM d L T x else 0
          dm_admissible := fun W => by
            split_ifs with hW
            · subst hW; exact ⟨hdm, fun _ y hy => by simp at hy⟩
            · exact ⟨⟨Matrix.PosSemidef.zero, by rw [sub_zero]; exact Matrix.PosSemidef.one⟩,
                fun _ _ _ _ => rfl⟩ }
      have hge := freeEnergyFunc_ge_neg_finitePressure hL U T hT x μh fG
      have hsh : shannonEnt fG.heavyLaw = 0 := by
        unfold shannonEnt; simp only [neg_eq_zero]
        refine Finset.sum_eq_zero fun W _ => by dsimp [fG]; split_ifs <;> simp
      have hF : freeEnergyFunc d L U T x μh fG = -freePressureL d L T x * ((L ^ d : ℕ) : ℝ) := by
        unfold freeEnergyFunc
        rw [hsh, mul_zero, sub_zero]
        simp only [fG, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero]
        have helec_sub : elecEnergy U x ∅ (freeGasDM d L T x) - T * trBinEnt (freeGasDM d L T x) =
            ∑ y : Torus d L, (((hoppingMatrix d L - (x : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) *
              freeGasDM d L T x - (T : ℂ) • opBinEnt (freeGasDM d L T x)) y y).re := by
          unfold elecEnergy trBinEnt
          cases U with
          | finite u =>
            dsimp only
            simp only [Finset.sum_empty, mul_zero, add_zero, Matrix.trace, Matrix.diag_apply,
              Complex.re_sum, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_re,
              Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              Finset.mul_sum, Finset.sum_sub_distrib]
          | infinite =>
            dsimp only
            simp only [add_zero, Matrix.trace, Matrix.diag_apply,
              Complex.re_sum, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_re,
              Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              Finset.mul_sum, Finset.sum_sub_distrib]
        rw [helec_sub]
        simp_rw [hdiag]
        simp [Torus, mul_comm]
      rw [hF] at hge
      nlinarith
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hbnd := freePressureL_bounds d hd {x} isCompact_singleton
      (Set.singleton_subset_iff.mpr hx) ε hε
    have hev : ∀ᶠ L : ℕ in Filter.atTop,
        freePressureZero d x - ε ≤ finitePressureNat d L U T x μh := by
      filter_upwards [hbnd, Filter.eventually_ge_atTop 3] with L hLb hL
      letI : NeZero L := neZeroOfThreeLe hL
      have h1 := (hLb hL x rfl T hT).1
      have h2 := hL_le L hL
      simpa [finitePressureNat, hL] using h1.trans h2
    have hlim := ge_of_tendsto (sys.pressure_tendsto x μh) hev
    linarith
  have hdisp_abs : ∀ k : Fin d → ℝ, |dispersion d k| ≤ 2 * (d : ℝ) := by
    intro k; unfold dispersion
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |∑ j : Fin d, Real.cos (k j)| ≤ (d : ℝ) := by
      calc |∑ j : Fin d, Real.cos (k j)|
          ≤ ∑ j : Fin d, |Real.cos (k j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin d, (1 : ℝ) := Finset.sum_le_sum fun j _ => Real.abs_cos_le_one _
        _ = (d : ℝ) := by simp
    linarith
  have hge0 := pressure_ge_zero_mu_muh hT sys μ μh
  by_cases hlt : μ ≤ -(2 * (d : ℝ))
  · have hp0 : freePressureZero d μ = 0 := by
      unfold freePressureZero
      have hzero : ∀ k : Fin d → ℝ, max 0 (μ - dispersion d k) = 0 := fun k => by
        have := (abs_le.mp (hdisp_abs k)).1
        exact max_eq_left (by linarith)
      simp [hzero]
    rw [hp0]; exact hge0.1
  · push_neg at hlt
    by_cases hgt : μ < 2 * (d : ℝ)
    · exact hIoo μ ⟨hlt, hgt⟩
    · push_neg at hgt
      -- Show `freePressureZero d (2*d) ≤ 2*d`, then use MVT with `freeDensity d ≤ 1`
      have hsum_disp_even : ∀ (m : ℕ) (hm : 2 ≤ m),
          letI : NeZero (2 * m) := ⟨by omega⟩
          ∑ k : Torus d (2 * m), dispersion d (torusMom (2 * m) k) = 0 := by
        intro m hm
        letI : NeZero (2 * m) := ⟨by omega⟩
        let e : Torus d (2 * m) ≃ Torus d (2 * m) :=
          Equiv.addRight (fun _ : Fin d => (m : ZMod (2 * m)))
        have hneg : ∀ k : Torus d (2 * m),
            dispersion d (torusMom (2 * m) (e k)) = -dispersion d (torusMom (2 * m) k) := by
          intro k
          unfold dispersion
          rw [show (-2 : ℝ) * ∑ j : Fin d, Real.cos (torusMom (2 * m) (e k) j) =
              2 * ∑ j : Fin d, -Real.cos (torusMom (2 * m) (e k) j) by
                rw [Finset.sum_neg_distrib]; ring]
          rw [show -((-2 : ℝ) * ∑ j : Fin d, Real.cos (torusMom (2 * m) k j)) =
              2 * ∑ j : Fin d, Real.cos (torusMom (2 * m) k j) by ring]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp [e, torusMom]
          have h2m_pos : (0 : ℝ) < (2 * m : ℕ) := Nat.cast_pos.mpr (by omega)
          have hval : (k j + (m : ZMod (2 * m))).val =
              if (k j).val < m then (k j).val + m else (k j).val - m := by
            have hk_lt : (k j).val < 2 * m := ZMod.val_lt (k j)
            split_ifs with hkm
            · have hcast : (((k j).val + m : ℕ) : ZMod (2 * m)) = k j + (m : ZMod (2 * m)) := by
                rw [Nat.cast_add, ZMod.natCast_zmod_val]
              rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
            · have hcast : (((k j).val - m : ℕ) : ZMod (2 * m)) = k j + (m : ZMod (2 * m)) := by
                have h1 : (k j).val - m + 2 * m = (k j).val + m := by omega
                have h2 : (((k j).val - m + 2 * m : ℕ) : ZMod (2 * m)) =
                    (((k j).val + m : ℕ) : ZMod (2 * m)) := by rw [h1]
                rw [Nat.cast_add, ZMod.natCast_self, add_zero] at h2
                rw [h2, Nat.cast_add, ZMod.natCast_zmod_val]
              rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
          rw [hval]
          split_ifs with hkm
          · push_cast
            have harg : 2 * Real.pi / (2 * (m : ℝ)) * ((k j).val + m) =
                2 * Real.pi / (2 * (m : ℝ)) * (k j).val + Real.pi := by
              field_simp
            rw [harg, Real.cos_add_pi, neg_neg]
          · have hge_m : m ≤ (k j).val := by omega
            rw [Nat.cast_sub hge_m]
            push_cast
            have harg : 2 * Real.pi / (2 * (m : ℝ)) * ((k j).val - m) =
                2 * Real.pi / (2 * (m : ℝ)) * (k j).val - Real.pi := by
              field_simp
            rw [harg, Real.cos_sub_pi, neg_neg]
        have hsum_eq : ∑ k : Torus d (2 * m), dispersion d (torusMom (2 * m) (e k)) =
            ∑ k : Torus d (2 * m), dispersion d (torusMom (2 * m) k) :=
          Equiv.sum_comp e (fun k => dispersion d (torusMom (2 * m) k))
        simp_rw [hneg, Finset.sum_neg_distrib] at hsum_eq
        linarith
      have hp0_2d : freePressureZero d (2 * (d : ℝ)) ≤ 2 * (d : ℝ) := by
        have hfb := free_band_properties d hd
        have hcont : Continuous (freePressureZero d) :=
          continuous_iff_continuousAt.mpr fun x => (hfb.2.2.2.2.1 x).continuousAt
        have hseq : ∀ n : ℕ, freePressureZero d (2 * (d : ℝ) - 1 / ((n : ℝ) + 1)) ≤ 2 * (d : ℝ) := by
          intro n
          set xn : ℝ := 2 * (d : ℝ) - 1 / ((n : ℝ) + 1)
          have hxn_mem : xn ∈ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ)) := by
            have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
            have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
            have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            exact ⟨by linarith, by linarith⟩
          refine le_of_forall_pos_le_add fun ε hε => ?_
          have hriem := (torus_free_band_riemann_convergence d hd {xn} isCompact_singleton
            (Set.singleton_subset_iff.mpr hxn_mem)).2 ε hε
          rw [Filter.eventually_atTop] at hriem
          obtain ⟨L₀, hL₀⟩ := hriem
          let m : ℕ := max L₀ 2
          have hm2 : 2 ≤ m := le_max_right _ _
          have h2m_ge : L₀ ≤ 2 * m := by have := le_max_left L₀ 2; omega
          have h2m_3 : 3 ≤ 2 * m := by omega
          have happrox := hL₀ (2 * m) h2m_ge h2m_3 xn rfl
          letI : NeZero (2 * m) := neZeroOfThreeLe h2m_3
          have hN_pos : (0 : ℝ) < (((2 * m) ^ d : ℕ) : ℝ) := by positivity
          have hsum_le : ∑ k : Torus d (2 * m), max 0 (xn - dispersion d (torusMom (2 * m) k)) ≤
              2 * (d : ℝ) * (((2 * m) ^ d : ℕ) : ℝ) := by
            have hpt : ∀ k : Torus d (2 * m),
                max 0 (xn - dispersion d (torusMom (2 * m) k)) ≤
                  2 * (d : ℝ) - dispersion d (torusMom (2 * m) k) := by
              intro k
              have hk := abs_le.mp (hdisp_abs (torusMom (2 * m) k))
              have hpos_inv : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              exact max_le (by linarith) (by dsimp [xn]; linarith)
            calc ∑ k : Torus d (2 * m), max 0 (xn - dispersion d (torusMom (2 * m) k))
                ≤ ∑ k : Torus d (2 * m), (2 * (d : ℝ) - dispersion d (torusMom (2 * m) k)) :=
                  Finset.sum_le_sum fun k _ => hpt k
              _ = (∑ _k : Torus d (2 * m), (2 * (d : ℝ))) -
                  ∑ k : Torus d (2 * m), dispersion d (torusMom (2 * m) k) :=
                  Finset.sum_sub_distrib _ _
              _ = 2 * (d : ℝ) * (((2 * m) ^ d : ℕ) : ℝ) := by
                  rw [hsum_disp_even m hm2, sub_zero, Finset.sum_const, Finset.card_univ,
                    nsmul_eq_mul, mul_comm]; simp [Torus]
          have hdiv_le : (∑ k : Torus d (2 * m), max 0 (xn - dispersion d (torusMom (2 * m) k))) /
              (((2 * m) ^ d : ℕ) : ℝ) ≤ 2 * (d : ℝ) :=
            (div_le_iff₀ hN_pos).mpr hsum_le
          have habs := abs_le.mp happrox
          linarith
        have htend : Filter.Tendsto (fun n : ℕ => 2 * (d : ℝ) - 1 / ((n : ℝ) + 1))
            Filter.atTop (nhds (2 * (d : ℝ))) := by
          have h0 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using tendsto_const_nhds.sub h0
        exact le_of_tendsto (hcont.continuousAt.tendsto.comp htend)
          (Filter.Eventually.of_forall hseq)
      have hn_le1 : ∀ x : ℝ, freeDensity d x ≤ 1 := by
        intro x
        unfold freeDensity
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        have hvol_bz : MeasureTheory.volume (brillouinZone d) =
            ENNReal.ofReal ((2 * Real.pi) ^ d) := by
          unfold brillouinZone
          rw [MeasureTheory.volume_pi_pi]
          simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
          rw [← ENNReal.ofReal_pow (le_of_lt h2pi)]
        have hsub : {k : Fin d → ℝ | k ∈ brillouinZone d ∧ dispersion d k < x} ⊆
            brillouinZone d := fun k hk => hk.1
        have hle_enn : MeasureTheory.volume {k : Fin d → ℝ | k ∈ brillouinZone d ∧ dispersion d k < x} ≤
            ENNReal.ofReal ((2 * Real.pi) ^ d) :=
          (MeasureTheory.measure_mono hsub).trans (le_of_eq hvol_bz)
        have hle_real : (MeasureTheory.volume {k : Fin d → ℝ | k ∈ brillouinZone d ∧ dispersion d k < x}).toReal ≤
            (2 * Real.pi) ^ d := by
          have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
          rwa [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt h2pi) d)] at h1
        have hpow_pos : (0 : ℝ) < (2 * Real.pi) ^ (-(d : ℝ)) := Real.rpow_pos_of_pos h2pi _
        calc (2 * Real.pi) ^ (-(d : ℝ)) *
              (MeasureTheory.volume {k : Fin d → ℝ | k ∈ brillouinZone d ∧ dispersion d k < x}).toReal
            ≤ (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ d :=
              mul_le_mul_of_nonneg_left hle_real (le_of_lt hpow_pos)
          _ = 1 := by
              rw [Real.rpow_neg (le_of_lt h2pi), Real.rpow_natCast, inv_mul_cancel₀ (pow_ne_zero d (ne_of_gt h2pi))]
      have hp0_le_μ : freePressureZero d μ ≤ μ := by
        rcases eq_or_lt_of_le hgt with rfl | hlt2
        · exact hp0_2d
        · have hfb := free_band_properties d hd
          obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (freePressureZero d) (freeDensity d) hlt2
            (fun x _ => (hfb.2.2.2.2.1 x).continuousAt.continuousWithinAt)
            (fun x _ => hfb.2.2.2.2.1 x)
          have hdiff : freePressureZero d μ - freePressureZero d (2 * (d : ℝ)) =
              freeDensity d c * (μ - 2 * (d : ℝ)) := by
            rw [eq_div_iff (by linarith)] at hc; linarith
          have hc1 := hn_le1 c
          nlinarith
      exact hp0_le_μ.trans hge0.2.1

private theorem exists_subgrad2_pressure_of_interior {d : ℕ} {U : Repulsion} {T : ℝ} (hT : 0 < T)
    (sys : InfiniteSystemInput d U T hT) (p : ℝ × ℝ)
    (hp : 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1) :
    ∃ u : ℝ × ℝ, IsSubgrad2 (fun q : ℝ × ℝ => pressure d U T q.1 q.2) u p := by
  let Φ : ℝ × ℝ → ℝ := fun q => pressure d U T q.1 q.2 - q.1 * p.1 - q.2 * p.2
  have hΦ_cont : Continuous Φ := by
    have hlip := (pressure_mono_and_lip hT sys).2.2
    have hP_cont : Continuous (fun q : ℝ × ℝ => pressure d U T q.1 q.2) := by
      rw [Metric.continuous_iff]
      intro q ε hε
      refine ⟨ε / 2, by positivity, fun q' hq' => ?_⟩
      rw [Real.dist_eq]
      have h1 : |q'.1 - q.1| < ε / 2 := lt_of_le_of_lt (le_max_left _ _) hq'
      have h2 : |q'.2 - q.2| < ε / 2 := lt_of_le_of_lt (le_max_right _ _) hq'
      linarith [hlip q' q]
    exact (hP_cont.sub (continuous_fst.mul continuous_const)).sub (continuous_snd.mul continuous_const)
  let c : ℝ := min p.1 (min p.2 (1 - p.1 - p.2))
  have hc_pos : 0 < c := lt_min hp.1 (lt_min hp.2.1 (by linarith [hp.2.2]))
  have hcoerc : ∀ q : ℝ × ℝ, (c / 2) * (|q.1| + |q.2|) ≤ Φ q := by
    intro q
    obtain ⟨h0, h1, h2⟩ := pressure_ge_zero_mu_muh hT sys q.1 q.2
    have hc1 : c ≤ p.1 := min_le_left _ _
    have hc2 : c ≤ p.2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hc3 : c ≤ 1 - p.1 - p.2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hid : Φ q = (1 - p.1 - p.2) * pressure d U T q.1 q.2 +
        p.1 * (pressure d U T q.1 q.2 - q.1) +
        p.2 * (pressure d U T q.1 q.2 - q.2) := by dsimp [Φ]; ring
    have ht1 : 0 ≤ (1 - p.1 - p.2) * pressure d U T q.1 q.2 :=
      mul_nonneg (by linarith [hp.2.2]) h0
    have ht2 : 0 ≤ p.1 * (pressure d U T q.1 q.2 - q.1) :=
      mul_nonneg (le_of_lt hp.1) (by linarith)
    have ht3 : 0 ≤ p.2 * (pressure d U T q.1 q.2 - q.2) :=
      mul_nonneg (le_of_lt hp.2.1) (by linarith)
    have hq1 : c * |q.1| ≤ Φ q := by
      rcases le_total 0 q.1 with hpos | hneg
      · rw [abs_of_nonneg hpos]
        have : c * q.1 ≤ (1 - p.1 - p.2) * pressure d U T q.1 q.2 := by nlinarith
        linarith
      · rw [abs_of_nonpos hneg]
        have : c * (-q.1) ≤ p.1 * (pressure d U T q.1 q.2 - q.1) := by nlinarith
        linarith
    have hq2 : c * |q.2| ≤ Φ q := by
      rcases le_total 0 q.2 with hpos | hneg
      · rw [abs_of_nonneg hpos]
        have : c * q.2 ≤ (1 - p.1 - p.2) * pressure d U T q.1 q.2 := by nlinarith
        linarith
      · rw [abs_of_nonpos hneg]
        have : c * (-q.2) ≤ p.2 * (pressure d U T q.1 q.2 - q.2) := by nlinarith
        linarith
    linarith
  let R : ℝ := (2 / c) * (|Φ (0, 0)| + 1)
  have hR_pos : 0 < R := by positivity
  let B : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  have hB_comp : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hB_ne : B.Nonempty := ⟨(0, 0), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨u, huB, hu_min⟩ := hB_comp.exists_isMinOn hB_ne hΦ_cont.continuousOn
  refine ⟨u, fun q => ?_⟩
  have hΦ_le : Φ u ≤ Φ q := by
    by_cases hqB : q ∈ B
    · exact hu_min hqB
    · have hu0 : Φ u ≤ Φ (0, 0) := hu_min ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hbig : R < |q.1| + |q.2| := by
        by_contra hle
        push_neg at hle
        have h1 : |q.1| ≤ R := by linarith [abs_nonneg q.2]
        have h2 : |q.2| ≤ R := by linarith [abs_nonneg q.1]
        exact hqB ⟨abs_le.mp h1, abs_le.mp h2⟩
      have hΦq : |Φ (0, 0)| + 1 < Φ q := by
        have h1 := hcoerc q
        have h2 : (c / 2) * R = |Φ (0, 0)| + 1 := by
          dsimp [R]; field_simp [ne_of_gt hc_pos]
        nlinarith
      linarith [le_abs_self (Φ (0, 0))]
  dsimp [Φ] at hΦ_le ⊢
  linarith

private theorem mem_convexHull_union_convex {S₁ S₂ : Set (ℝ × ℝ)}
    (h1 : Convex ℝ S₁) (h2 : Convex ℝ S₂) {p : ℝ × ℝ}
    (hp : p ∈ convexHull ℝ (S₁ ∪ S₂)) :
    p ∈ S₁ ∨ p ∈ S₂ ∨
      ∃ p₁ ∈ S₁, ∃ p₂ ∈ S₂, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        p = ((1 - t) * p₁.1 + t * p₂.1, (1 - t) * p₁.2 + t * p₂.2) := by
  let U : Set (ℝ × ℝ) := S₁ ∪ S₂ ∪
    {q : ℝ × ℝ | ∃ p₁ ∈ S₁, ∃ p₂ ∈ S₂, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      q = (1 - t) • p₁ + t • p₂}
  have hsub : S₁ ∪ S₂ ⊆ U := Set.subset_union_left
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    have hrep : ∀ z ∈ U,
        (∃ z1 ∈ S₁, z = z1) ∨ (∃ z2 ∈ S₂, z = z2) ∨
        (∃ z1 ∈ S₁, ∃ z2 ∈ S₂, ∃ s ∈ Set.Icc (0 : ℝ) 1, z = (1 - s) • z1 + s • z2) := by
      rintro z ((h | h) | ⟨z1, hz1, z2, hz2, s, hs, rfl⟩)
      · exact Or.inl ⟨z, h, rfl⟩
      · exact Or.inr (Or.inl ⟨z, h, rfl⟩)
      · exact Or.inr (Or.inr ⟨z1, hz1, z2, hz2, s, hs, rfl⟩)
    -- Every element of U is `(1 - s) • z1 + s • z2` if both nonempty, or stays in the same set
    -- Handle by splitting whether `x`, `y` have S₁ and S₂ components
    have hcomb_pair : ∀ (x1 y1 : ℝ × ℝ), x1 ∈ S₁ → y1 ∈ S₁ →
        ∀ (x2 y2 : ℝ × ℝ), x2 ∈ S₂ → y2 ∈ S₂ →
        ∀ (sx sy : ℝ), sx ∈ Set.Icc (0 : ℝ) 1 → sy ∈ Set.Icc (0 : ℝ) 1 →
        a • ((1 - sx) • x1 + sx • x2) + b • ((1 - sy) • y1 + sy • y2) ∈ U := by
      intro x1 y1 hx1 hy1 x2 y2 hx2 hy2 sx sy hsx hsy
      let w1 : ℝ := a * (1 - sx) + b * (1 - sy)
      let w2 : ℝ := a * sx + b * sy
      have hw1 : 0 ≤ w1 := add_nonneg (mul_nonneg ha (by linarith [hsx.2])) (mul_nonneg hb (by linarith [hsy.2]))
      have hw2 : 0 ≤ w2 := add_nonneg (mul_nonneg ha hsx.1) (mul_nonneg hb hsy.1)
      have hsum : w1 + w2 = 1 := by dsimp [w1, w2]; linarith
      by_cases hw10 : w1 = 0
      · have h1a : a * (1 - sx) = 0 := by nlinarith [mul_nonneg ha (by linarith [hsx.2] : 0 ≤ 1 - sx), mul_nonneg hb (by linarith [hsy.2] : 0 ≤ 1 - sy)]
        have h1b : b * (1 - sy) = 0 := by linarith
        have hw21 : w2 = 1 := by linarith
        have hmem2 : (a * sx) • x2 + (b * sy) • y2 ∈ S₂ :=
          h2 hx2 hy2 (mul_nonneg ha hsx.1) (mul_nonneg hb hsy.1) hw21
        have heq : a • ((1 - sx) • x1 + sx • x2) + b • ((1 - sy) • y1 + sy • y2) =
            (a * sx) • x2 + (b * sy) • y2 := by
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linear_combination x1.1 * h1a + y1.1 * h1b
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linear_combination x1.2 * h1a + y1.2 * h1b
        rw [heq]; exact Or.inl (Or.inr hmem2)
      · by_cases hw20 : w2 = 0
        · have h2a : a * sx = 0 := by nlinarith [mul_nonneg ha hsx.1, mul_nonneg hb hsy.1]
          have h2b : b * sy = 0 := by linarith
          have hw11 : w1 = 1 := by linarith
          have hmem1 : (a * (1 - sx)) • x1 + (b * (1 - sy)) • y1 ∈ S₁ :=
            h1 hx1 hy1 (mul_nonneg ha (by linarith [hsx.2])) (mul_nonneg hb (by linarith [hsy.2])) hw11
          have heq : a • ((1 - sx) • x1 + sx • x2) + b • ((1 - sy) • y1 + sy • y2) =
              (a * (1 - sx)) • x1 + (b * (1 - sy)) • y1 := by
            ext
            · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linear_combination x2.1 * h2a + y2.1 * h2b
            · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linear_combination x2.2 * h2a + y2.2 * h2b
          rw [heq]; exact Or.inl (Or.inl hmem1)
        · have hw1_pos : 0 < w1 := lt_of_le_of_ne hw1 (Ne.symm hw10)
          have hw2_pos : 0 < w2 := lt_of_le_of_ne hw2 (Ne.symm hw20)
          let p1 : ℝ × ℝ := (a * (1 - sx) / w1) • x1 + (b * (1 - sy) / w1) • y1
          let p2 : ℝ × ℝ := (a * sx / w2) • x2 + (b * sy / w2) • y2
          have hp1 : p1 ∈ S₁ := h1 hx1 hy1
            (div_nonneg (mul_nonneg ha (by linarith [hsx.2])) hw1)
            (div_nonneg (mul_nonneg hb (by linarith [hsy.2])) hw1)
            (by rw [← add_div, div_self hw10])
          have hp2 : p2 ∈ S₂ := h2 hx2 hy2
            (div_nonneg (mul_nonneg ha hsx.1) hw2)
            (div_nonneg (mul_nonneg hb hsy.1) hw2)
            (by rw [← add_div, div_self hw20])
          right
          refine ⟨p1, hp1, p2, hp2, w2, ⟨hw2, by linarith⟩, ?_⟩
          have h1mw2 : 1 - w2 = w1 := by linarith
          rw [h1mw2]
          ext <;> dsimp [p1, p2] <;> field_simp [hw10, hw20] <;> ring
    rcases hrep x hx with ⟨x1, hx1, rfl⟩ | ⟨x2, hx2, rfl⟩ | ⟨x1, hx1, x2, hx2, sx, hsx, rfl⟩ <;>
    rcases hrep y hy with ⟨y1, hy1, rfl⟩ | ⟨y2, hy2, rfl⟩ | ⟨y1, hy1, y2, hy2, sy, hsy, rfl⟩
    · exact Or.inl (Or.inl (h1 hx1 hy1 ha hb hab))
    · right; refine ⟨x, hx1, y, hy2, b, ⟨hb, by linarith⟩, ?_⟩
      rw [show 1 - b = a by linarith]
    · simpa using hcomb_pair x y1 hx1 hy1 y2 y2 hy2 hy2 0 sy ⟨le_rfl, zero_le_one⟩ hsy
    · right; refine ⟨y, hy1, x, hx2, a, ⟨ha, by linarith⟩, ?_⟩
      rw [show 1 - a = b by linarith, add_comm]
    · exact Or.inl (Or.inr (h2 hx2 hy2 ha hb hab))
    · simpa using hcomb_pair y1 y1 hy1 hy1 x y2 hx2 hy2 1 sy ⟨zero_le_one, le_rfl⟩ hsy
    · simpa using hcomb_pair x1 y hx1 hy1 x2 x2 hx2 hx2 sx 0 hsx ⟨le_rfl, zero_le_one⟩
    · simpa using hcomb_pair x1 x1 hx1 hx1 x2 y hx2 hy2 sx 1 hsx ⟨zero_le_one, le_rfl⟩
    · exact hcomb_pair x1 y1 hx1 hy1 x2 y2 hx2 hy2 sx sy hsx hsy
  have hpU : p ∈ U := convexHull_min hsub hU_conv hp
  rcases hpU with (h | h) | ⟨p1, hp1, p2, hp2, t, ht, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨p1, hp1, p2, hp2, t, ht, by ext <;> simp [smul_eq_mul]⟩)

set_option maxHeartbeats 1200000 in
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
                      (1 - θ) * freeEnergy d U T p₁.1 p₁.2 + θ * freeEnergy d U T p₂.1 p₂.2 := by
  by_cases hD_ne : D.Nonempty
  swap
  · refine ⟨1, zero_lt_one, fun ν _ _ => ⟨1, zero_lt_one, fun _ _ _ _ _ p hp => ?_⟩⟩
    exact absurd ⟨p, hp⟩ hD_ne
  obtain ⟨hn_cont, hn_strict, hn_Ioo, hn_bij, hp0_deriv, hp0_conv⟩ := free_band_properties d hd
  have hD_n_cont : ContinuousOn (fun p : ℝ × ℝ => p.1 / (1 - p.2)) D := by
    refine continuousOn_fst.div (continuousOn_const.sub continuousOn_snd) fun p hp => ?_
    have h1 := hD_sub hp
    linarith [h1.1, h1.2.2]
  obtain ⟨p_nmin, hp_nmin_D, hp_nmin⟩ := hD_comp.exists_isMinOn hD_ne hD_n_cont
  obtain ⟨p_nmax, hp_nmax_D, hp_nmax⟩ := hD_comp.exists_isMaxOn hD_ne hD_n_cont
  obtain ⟨p_rmin, hp_rmin_D, hp_rmin⟩ := hD_comp.exists_isMinOn hD_ne continuousOn_snd
  obtain ⟨p_rmax, hp_rmax_D, hp_rmax⟩ := hD_comp.exists_isMaxOn hD_ne continuousOn_snd
  set n_min : ℝ := p_nmin.1 / (1 - p_nmin.2)
  set n_max : ℝ := p_nmax.1 / (1 - p_nmax.2)
  set ρ_min : ℝ := p_rmin.2
  set ρ_max : ℝ := p_rmax.2
  have hn_min_pos : 0 < n_min := div_pos (hD_sub hp_nmin_D).1 (by linarith [(hD_sub hp_nmin_D).1, (hD_sub hp_nmin_D).2.2])
  have hn_max_lt1 : n_max < 1 := (div_lt_one (by linarith [(hD_sub hp_nmax_D).1, (hD_sub hp_nmax_D).2.2])).mpr (by linarith [(hD_sub hp_nmax_D).2.2])
  have hn_min_le_max : n_min ≤ n_max := hp_nmin hp_nmax_D
  have hρ_min_pos : 0 < ρ_min := (hD_sub hp_rmin_D).2.1
  have hρ_max_lt1 : ρ_max < 1 := by linarith [(hD_sub hp_rmax_D).1, (hD_sub hp_rmax_D).2.2]
  obtain ⟨μ_min, ⟨hμ_min_Ioo, hμ_min_eq⟩, _⟩ := hn_bij n_min ⟨hn_min_pos, lt_of_le_of_lt hn_min_le_max hn_max_lt1⟩
  obtain ⟨μ_max, ⟨hμ_max_Ioo, hμ_max_eq⟩, _⟩ := hn_bij n_max ⟨lt_of_lt_of_le hn_min_pos hn_min_le_max, hn_max_lt1⟩
  have hμ_le : μ_min ≤ μ_max := by
    by_contra hlt
    push_neg at hlt
    have := hn_strict hμ_max_Ioo hμ_min_Ioo hlt
    linarith
  let a : ℝ := (-(2 * (d : ℝ)) + μ_min) / 2
  let b : ℝ := (μ_max + 2 * (d : ℝ)) / 2
  have ha_gt : -(2 * (d : ℝ)) < a := by dsimp [a]; linarith [hμ_min_Ioo.1]
  have ha_lt : a < μ_min := by dsimp [a]; linarith [hμ_min_Ioo.1]
  have hb_gt : μ_max < b := by dsimp [b]; linarith [hμ_max_Ioo.2]
  have hb_lt : b < 2 * (d : ℝ) := by dsimp [b]; linarith [hμ_max_Ioo.2]
  let K : Set ℝ := Set.Icc a b
  have hK_comp : IsCompact K := isCompact_Icc
  have hK_sub : K ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ)) := fun x hx =>
    ⟨lt_of_lt_of_le ha_gt hx.1, lt_of_le_of_lt hx.2 hb_lt⟩
  obtain ⟨U₀_thm, hU₀_thm_pos, h_thm⟩ := theorem_1_1 d hd K hK_comp hK_sub hEnt hConv sys
  obtain ⟨U₁_lem, hU₁_lem_pos, h_lem33⟩ := lemma_3_3 d hd K hK_comp hK_sub hConv sys
  refine ⟨max U₀_thm U₁_lem, lt_of_lt_of_le hU₀_thm_pos (le_max_left _ _), ?_⟩
  intro ν hν_pos hν_le
  let ν'' : ℝ := min (ν / 8) (min (ρ_min / 2) ((1 - ρ_max) / 2))
  have hν''_pos : 0 < ν'' := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hν''_le_ν8 : ν'' ≤ ν / 8 := min_le_left _ _
  have hν''_le_14 : ν'' ≤ 1 / 4 := by linarith
  have hν''_lt_ρ : ∀ p ∈ D, ν'' < p.2 ∧ p.2 < 1 - ν'' := fun p hp => by
    have h1 : ρ_min ≤ p.2 := hp_rmin hp
    have h2 : p.2 ≤ ρ_max := hp_rmax hp
    have h3 : ν'' ≤ ρ_min / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have h4 : ν'' ≤ (1 - ρ_max) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  -- Uniform continuity of `freeDensity d` on `K`
  have huc := Metric.uniformContinuousOn_iff.mp (hK_comp.uniformContinuousOn_of_continuous hn_cont.continuousOn)
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := huc (ν / 4) (by linarith)
  let ε : ℝ := min (δ_uc / 2) (min ((μ_min - a) / 2) ((b - μ_max) / 2))
  have hε_pos : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hε_lt_uc : ε < δ_uc := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_left : ∀ x ∈ Set.Icc μ_min μ_max, a < x - ε := fun x hx => by
    have : ε ≤ (μ_min - a) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith [hx.1]
  have hε_right : ∀ x ∈ Set.Icc μ_min μ_max, x + ε < b := fun x hx => by
    have : ε ≤ (b - μ_max) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith [hx.2]
  -- Uniform positive lower bound `m₀ > 0` for `(p₀(μ) - μ n) - (p₀(μ_n) - μ_n n)` when `|μ - μ_n| ≥ ε`
  have hI_comp : IsCompact (Set.Icc μ_min μ_max) := isCompact_Icc
  have hI_ne : (Set.Icc μ_min μ_max).Nonempty := ⟨μ_min, le_rfl, hμ_le⟩
  obtain ⟨xL, hxL_mem, hxL_min⟩ := hI_comp.exists_isMinOn hI_ne
    ((hn_cont.sub (hn_cont.comp (continuous_id.sub (continuous_const (y := ε / 2))))).continuousOn
      (s := Set.Icc μ_min μ_max))
  obtain ⟨xR, hxR_mem, hxR_min⟩ := hI_comp.exists_isMinOn hI_ne
    (((hn_cont.comp (continuous_id.add (continuous_const (y := ε / 2)))).sub hn_cont).continuousOn
      (s := Set.Icc μ_min μ_max))
  set mL : ℝ := freeDensity d xL - freeDensity d (xL - ε / 2)
  set mR : ℝ := freeDensity d (xR + ε / 2) - freeDensity d xR
  have hmL_pos : 0 < mL := by
    have h1 : xL - ε / 2 ∈ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ)) :=
      ⟨by linarith [hε_left xL hxL_mem, ha_gt], by linarith [hxL_mem.2, hμ_max_Ioo.2]⟩
    have h2 : xL ∈ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ)) :=
      ⟨by linarith [hxL_mem.1, hμ_min_Ioo.1], by linarith [hxL_mem.2, hμ_max_Ioo.2]⟩
    have := hn_strict h1 h2 (by linarith)
    linarith
  have hmR_pos : 0 < mR := by
    have h1 : xR ∈ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ)) :=
      ⟨by linarith [hxR_mem.1, hμ_min_Ioo.1], by linarith [hxR_mem.2, hμ_max_Ioo.2]⟩
    have h2 : xR + ε / 2 ∈ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ)) :=
      ⟨by linarith [hxR_mem.1, hμ_min_Ioo.1], by linarith [hε_right xR hxR_mem, hb_lt]⟩
    have := hn_strict h1 h2 (by linarith)
    linarith
  let m₀ : ℝ := (ε / 2) * min mL mR
  have hm₀_pos : 0 < m₀ := mul_pos (by linarith) (lt_min hmL_pos hmR_pos)
  have hgap : ∀ μ_n ∈ Set.Icc μ_min μ_max, ∀ μ : ℝ, ε ≤ |μ - μ_n| →
      m₀ ≤ (freePressureZero d μ - μ * freeDensity d μ_n) -
        (freePressureZero d μ_n - μ_n * freeDensity d μ_n) := by
    intro μ_n hμn μ hfar
    let g : ℝ → ℝ := fun x => freePressureZero d x - x * freeDensity d μ_n
    have hg_deriv : ∀ x : ℝ, HasDerivAt g (freeDensity d x - freeDensity d μ_n) x := fun x => by
      have h1 := hp0_deriv x
      have h2 : HasDerivAt (fun y : ℝ => y * freeDensity d μ_n) (freeDensity d μ_n) x := by
        simpa using (hasDerivAt_id x).mul_const (freeDensity d μ_n)
      exact h1.sub h2
    have hn_mono_all : ∀ x y : ℝ, x ≤ y → freeDensity d x ≤ freeDensity d y := fun x y hxy => by
      unfold freeDensity
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have hvol_bz : MeasureTheory.volume (brillouinZone d) = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
        unfold brillouinZone; rw [MeasureTheory.volume_pi_pi]
        simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← ENNReal.ofReal_pow (le_of_lt h2pi)]
      have hne_top : MeasureTheory.volume {k : Fin d → ℝ | k ∈ brillouinZone d ∧ dispersion d k < y} ≠ ⊤ :=
        ne_top_of_le_ne_top (hvol_bz ▸ ENNReal.ofReal_ne_top) (MeasureTheory.measure_mono fun k hk => hk.1)
      have hsub : {k : Fin d → ℝ | k ∈ brillouinZone d ∧ dispersion d k < x} ⊆
          {k : Fin d → ℝ | k ∈ brillouinZone d ∧ dispersion d k < y} :=
        fun k hk => ⟨hk.1, lt_of_lt_of_le hk.2 hxy⟩
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hne_top (MeasureTheory.measure_mono hsub))
        (le_of_lt (Real.rpow_pos_of_pos h2pi _))
    have hg_mono_sign : ∀ x y : ℝ, x ≤ y → y ≤ μ_n → g y ≤ g x := fun x y hxy hy => by
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun z => freeDensity d z - freeDensity d μ_n)
          hlt (fun z _ => (hg_deriv z).continuousAt.continuousWithinAt) (fun z _ => hg_deriv z)
        have hdiff : g y - g x = (freeDensity d c - freeDensity d μ_n) * (y - x) := by
          rw [eq_div_iff (by linarith)] at hslope; linarith
        have hnc : freeDensity d c ≤ freeDensity d μ_n := hn_mono_all c μ_n (le_trans (le_of_lt hc.2) hy)
        nlinarith
    have hg_mono_right : ∀ x y : ℝ, μ_n ≤ x → x ≤ y → g x ≤ g y := fun x y hx hxy => by
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun z => freeDensity d z - freeDensity d μ_n)
          hlt (fun z _ => (hg_deriv z).continuousAt.continuousWithinAt) (fun z _ => hg_deriv z)
        have hdiff : g y - g x = (freeDensity d c - freeDensity d μ_n) * (y - x) := by
          rw [eq_div_iff (by linarith)] at hslope; linarith
        have hnc : freeDensity d μ_n ≤ freeDensity d c := hn_mono_all μ_n c (le_trans hx (le_of_lt hc.1))
        nlinarith
    rcases le_abs.mp hfar with hpos | hneg
    · -- `μ ≥ μ_n + ε`
      have hstep1 : g (μ_n + ε) ≤ g μ := hg_mono_right (μ_n + ε) μ (by linarith) (by linarith)
      have hstep2 : g μ_n ≤ g (μ_n + ε / 2) := hg_mono_right μ_n (μ_n + ε / 2) le_rfl (by linarith)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun z => freeDensity d z - freeDensity d μ_n)
        (show μ_n + ε / 2 < μ_n + ε by linarith)
        (fun z _ => (hg_deriv z).continuousAt.continuousWithinAt) (fun z _ => hg_deriv z)
      have hdiff : g (μ_n + ε) - g (μ_n + ε / 2) = (freeDensity d c - freeDensity d μ_n) * (ε / 2) := by
        rw [eq_div_iff (by linarith)] at hslope; linarith
      have hc_gt : freeDensity d (μ_n + ε / 2) ≤ freeDensity d c :=
        le_of_lt (hn_strict ⟨by linarith [hμn.1, hμ_min_Ioo.1], by linarith [hε_right μ_n hμn, hb_lt]⟩
          ⟨by linarith [hc.1, hμn.1, hμ_min_Ioo.1], by linarith [hc.2, hε_right μ_n hμn, hb_lt]⟩ hc.1)
      have hmR_le : mR ≤ freeDensity d (μ_n + ε / 2) - freeDensity d μ_n := hxR_min hμn
      have hm0_le : m₀ ≤ mR * (ε / 2) := by
        dsimp [m₀]; nlinarith [min_le_right mL mR]
      change m₀ ≤ g μ - g μ_n
      nlinarith
    · -- `μ ≤ μ_n - ε`
      have hstep1 : g (μ_n - ε) ≤ g μ := hg_mono_sign μ (μ_n - ε) (by linarith) (by linarith)
      have hstep2 : g μ_n ≤ g (μ_n - ε / 2) := hg_mono_sign (μ_n - ε / 2) μ_n (by linarith) le_rfl
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun z => freeDensity d z - freeDensity d μ_n)
        (show μ_n - ε < μ_n - ε / 2 by linarith)
        (fun z _ => (hg_deriv z).continuousAt.continuousWithinAt) (fun z _ => hg_deriv z)
      have hdiff : g (μ_n - ε / 2) - g (μ_n - ε) = (freeDensity d c - freeDensity d μ_n) * (ε / 2) := by
        rw [eq_div_iff (by linarith)] at hslope; linarith
      have hc_lt : freeDensity d c ≤ freeDensity d (μ_n - ε / 2) :=
        le_of_lt (hn_strict ⟨by linarith [hc.1, hε_left μ_n hμn, ha_gt], by linarith [hc.2, hμn.2, hμ_max_Ioo.2]⟩
          ⟨by linarith [hε_left μ_n hμn, ha_gt], by linarith [hμn.2, hμ_max_Ioo.2]⟩ hc.2)
      have hmL_le : mL ≤ freeDensity d μ_n - freeDensity d (μ_n - ε / 2) := hxL_min hμn
      have hm0_le : m₀ ≤ mL * (ε / 2) := by
        dsimp [m₀]; nlinarith [min_le_left mL mR]
      change m₀ ≤ g μ - g μ_n
      nlinarith
  let ν' : ℝ := min ν'' ((1 - ρ_max) * m₀ / 2)
  have hν'_pos : 0 < ν' := lt_min hν''_pos (by positivity)
  have hν'_le_ν'' : ν' ≤ ν'' := min_le_left _ _
  obtain ⟨T_thm, hT_thm_pos, h_thm_ν⟩ := h_thm ν'' hν''_pos hν''_le_14
  obtain ⟨T_lem, hT_lem_pos, h_lem_ν⟩ := h_lem33 ν' hν'_pos
  refine ⟨min T_thm T_lem, lt_min hT_thm_pos hT_lem_pos, ?_⟩
  intro U hU T hT hT_le p hpD
  have hU_thm : U.ge U₀_thm := by
    cases U with
    | finite u => exact le_trans (le_max_left _ _) hU
    | infinite => trivial
  have hU_lem : U.ge U₁_lem := by
    cases U with
    | finite u => exact le_trans (le_max_right _ _) hU
    | infinite => trivial
  have hT_thm : T ≤ T_thm := le_trans hT_le (min_le_left _ _)
  have hT_lem : T ≤ T_lem := le_trans hT_le (min_le_right _ _)
  -- Step 1: Supporting plane `(μ, μh)` of `f` at `p` (= `IsSubgrad2 P (μ, μh) p`)
  obtain ⟨⟨μ, μh⟩, hsub_p⟩ := exists_subgrad2_pressure_of_interior hT (sys U T hT) p (hD_sub hpD)
  -- Step 2: Localize `μ` near `μ_n`
  set n_p : ℝ := p.1 / (1 - p.2)
  have h1mρ : 0 < 1 - p.2 := by linarith [(hD_sub hpD).1, (hD_sub hpD).2.2]
  have hn_p_mem : n_p ∈ Set.Icc n_min n_max := ⟨hp_nmin hpD, hp_nmax hpD⟩
  obtain ⟨μ_n, ⟨hμn_Ioo, hμn_eq⟩, _⟩ := hn_bij n_p
    ⟨lt_of_lt_of_le hn_min_pos hn_p_mem.1, lt_of_le_of_lt hn_p_mem.2 hn_max_lt1⟩
  have hμn_Icc : μ_n ∈ Set.Icc μ_min μ_max := by
    constructor
    · by_contra hlt; push_neg at hlt
      have := hn_strict hμn_Ioo hμ_min_Ioo hlt
      linarith [hn_p_mem.1]
    · by_contra hlt; push_neg at hlt
      have := hn_strict hμ_max_Ioo hμn_Ioo hlt
      linarith [hn_p_mem.2]
  have hμn_K : μ_n ∈ K := ⟨le_of_lt (lt_of_lt_of_le ha_lt hμn_Icc.1), le_of_lt (lt_of_le_of_lt hμn_Icc.2 hb_gt)⟩
  have h33_μn := (h_lem_ν μ_n hμn_K (freePressureZero d μ_n) U hU_lem T hT hT_lem).1.2
  have hP_μn : pressure d U T μ_n (freePressureZero d μ_n) ≤ freePressureZero d μ_n + ν' := by
    simpa [max_self] using h33_μn
  have hP_μ_ge_p0 : freePressureZero d μ ≤ pressure d U T μ μh :=
    freePressureZero_le_pressure hd hT (sys U T hT) μ μh
  have hP_μ_ge_μh : μh ≤ pressure d U T μ μh :=
    (pressure_ge_zero_mu_muh hT (sys U T hT) μ μh).2.2
  have hP_μ_conv : (1 - p.2) * freePressureZero d μ + p.2 * μh ≤ pressure d U T μ μh := by
    nlinarith [(hD_sub hpD).2.1]
  have hsub_at_μn := hsub_p (μ_n, freePressureZero d μ_n)
  dsimp at hsub_at_μn
  have hμ_gap_le : (freePressureZero d μ - μ * n_p) - (freePressureZero d μ_n - μ_n * n_p) ≤
      ν' / (1 - p.2) := by
    rw [le_div_iff₀ h1mρ]
    have hp1_eq : n_p * (1 - p.2) = p.1 := div_mul_cancel₀ p.1 (ne_of_gt h1mρ)
    have hmul_id : ((freePressureZero d μ - μ * n_p) - (freePressureZero d μ_n - μ_n * n_p)) * (1 - p.2) =
        (1 - p.2) * freePressureZero d μ - (1 - p.2) * freePressureZero d μ_n - (μ - μ_n) * p.1 := by
      linear_combination -(μ - μ_n) * hp1_eq
    linarith
  have hμ_close : |μ - μ_n| < ε := by
    by_contra hfar; push_neg at hfar
    have h1 := hgap μ_n hμn_Icc μ hfar
    rw [hμn_eq] at h1
    have hρ_le : p.2 ≤ ρ_max := hp_rmax hpD
    have h2 : ν' / (1 - p.2) < m₀ := by
      rw [div_lt_iff₀ h1mρ]
      have hν'2 : ν' ≤ (1 - ρ_max) * m₀ / 2 := min_le_right _ _
      nlinarith
    linarith
  have hμ_Ioo_ab : μ ∈ Set.Ioo a b := by
    have habs := abs_lt.mp hμ_close
    exact ⟨by linarith [hε_left μ_n hμn_Icc], by linarith [hε_right μ_n hμn_Icc]⟩
  have hμ_K : μ ∈ K := ⟨le_of_lt hμ_Ioo_ab.1, le_of_lt hμ_Ioo_ab.2⟩
  have hn_close : |freeDensity d μ - n_p| ≤ ν / 4 := by
    rw [← hμn_eq]
    have hdist : dist μ μ_n < δ_uc := by rw [Real.dist_eq]; exact lt_trans hμ_close hε_lt_uc
    exact le_of_lt (by simpa [Real.dist_eq] using hδ_uc μ hμ_K μ_n hμn_K hdist)
  -- Step 3: Force `μh = μh*` via `theorem_1_1`
  obtain ⟨μh_star, htrans, _⟩ := h_thm_ν μ hμ_K U hU_thm T hT hT_thm
  have hρ_bounds := hν''_lt_ρ p hpD
  have hμh_eq : μh = μh_star := by
    rcases lt_trichotomy μh μh_star with hlt | heq | hgt
    · have hle := htrans.2.2.1 μh hlt p.2 (fun μh' => by
        have h := hsub_p (μ, μh'); dsimp at h; linarith)
      linarith [hρ_bounds.1]
    · exact heq
    · have hge := htrans.2.2.2 μh hgt p.2 (fun μh' => by
        have h := hsub_p (μ, μh'); dsimp at h; linarith)
      linarith [hρ_bounds.2]
  subst hμh_eq
  -- Step 4: Apply Rockafellar Theorem 25.6 at `(μ, μh)`
  have hP_conv := pressure_convex hT (sys U T hT)
  have hp_hull := hConv.rockafellar_25_6 (fun q : ℝ × ℝ => pressure d U T q.1 q.2)
    hP_conv (μ, μh) p hsub_p
  let S₁ : Set (ℝ × ℝ) := {ξ : ℝ × ℝ |
    IsSubgrad2 (fun q : ℝ × ℝ => pressure d U T q.1 q.2) (μ, μh) ξ ∧
    ξ.2 ≤ ν'' ∧ |ξ.1 - (1 - ξ.2) * freeDensity d μ| ≤ ν''}
  let S₂ : Set (ℝ × ℝ) := {ξ : ℝ × ℝ |
    IsSubgrad2 (fun q : ℝ × ℝ => pressure d U T q.1 q.2) (μ, μh) ξ ∧
    1 - ν'' ≤ ξ.2 ∧ |ξ.1 - (1 - ξ.2) * freeDensity d μ| ≤ ν''}
  have hS_sub : {ξ : ℝ × ℝ | ∃ (u gu : ℕ → ℝ × ℝ),
      Filter.Tendsto u Filter.atTop (nhds (μ, μh)) ∧
      Filter.Tendsto gu Filter.atTop (nhds ξ) ∧
      ∀ n : ℕ, HasFDerivAt (fun q : ℝ × ℝ => pressure d U T q.1 q.2)
        ((gu n).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (gu n).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) (u n)} ⊆ S₁ ∪ S₂ := by
    rintro ξ ⟨u, gu, hu_lim, hgu_lim, hfd⟩
    have hsub_n : ∀ n, IsSubgrad2 (fun q : ℝ × ℝ => pressure d U T q.1 q.2) (u n) (gu n) :=
      fun n => isSubgrad2_of_hasFDerivAt_convex hP_conv (u n) (gu n) (hfd n)
    -- Passing `IsSubgrad2` to the limit gives `IsSubgrad2 P (μ, μh) ξ`
    have hlip := (pressure_mono_and_lip hT (sys U T hT)).2.2
    have hP_cont : Continuous (fun q : ℝ × ℝ => pressure d U T q.1 q.2) := by
      rw [Metric.continuous_iff]
      intro q ε0 hε0
      refine ⟨ε0 / 2, by positivity, fun q' hq' => ?_⟩
      rw [Real.dist_eq]
      have h1 : |q'.1 - q.1| < ε0 / 2 := lt_of_le_of_lt (le_max_left _ _) hq'
      have h2 : |q'.2 - q.2| < ε0 / 2 := lt_of_le_of_lt (le_max_right _ _) hq'
      linarith [hlip q' q]
    have hu1 : Filter.Tendsto (fun n => (u n).1) Filter.atTop (nhds μ) :=
      continuous_fst.continuousAt.tendsto.comp hu_lim
    have hu2 : Filter.Tendsto (fun n => (u n).2) Filter.atTop (nhds μh) :=
      continuous_snd.continuousAt.tendsto.comp hu_lim
    have hgu1 : Filter.Tendsto (fun n => (gu n).1) Filter.atTop (nhds ξ.1) :=
      continuous_fst.continuousAt.tendsto.comp hgu_lim
    have hgu2 : Filter.Tendsto (fun n => (gu n).2) Filter.atTop (nhds ξ.2) :=
      continuous_snd.continuousAt.tendsto.comp hgu_lim
    have hξ_sub : IsSubgrad2 (fun q : ℝ × ℝ => pressure d U T q.1 q.2) (μ, μh) ξ := by
      intro q
      have hlim_lhs : Filter.Tendsto (fun n => pressure d U T (u n).1 (u n).2 +
          (gu n).1 * (q.1 - (u n).1) + (gu n).2 * (q.2 - (u n).2)) Filter.atTop
          (nhds (pressure d U T μ μh + ξ.1 * (q.1 - μ) + ξ.2 * (q.2 - μh))) :=
        ((hP_cont.continuousAt.tendsto.comp hu_lim).add
          (hgu1.mul (tendsto_const_nhds.sub hu1))).add
          (hgu2.mul (tendsto_const_nhds.sub hu2))
      exact le_of_tendsto hlim_lhs (Filter.Eventually.of_forall fun n => hsub_n n q)
    -- Eventually `u n` has `(u n).1 ∈ Set.Ioo a b ⊆ K`
    have hev_K : ∀ᶠ n : ℕ in Filter.atTop, (u n).1 ∈ K := by
      have hopen : Set.Ioo a b ∈ nhds μ := isOpen_Ioo.mem_nhds hμ_Ioo_ab
      filter_upwards [hu1.eventually hopen] with n hn
      exact ⟨le_of_lt hn.1, le_of_lt hn.2⟩
    have hev_33 : ∀ᶠ n : ℕ in Filter.atTop,
        |(gu n).1 - (1 - (gu n).2) * freeDensity d (u n).1| ≤ ν'' := by
      filter_upwards [hev_K] with n hnK
      have h := (h_lem_ν (u n).1 hnK (u n).2 U hU_lem T hT hT_lem).2 (gu n).1 (gu n).2 (hsub_n n)
      exact le_trans h hν'_le_ν''
    have hξ_33 : |ξ.1 - (1 - ξ.2) * freeDensity d μ| ≤ ν'' := by
      have hlim_abs : Filter.Tendsto (fun n => |(gu n).1 - (1 - (gu n).2) * freeDensity d (u n).1|)
          Filter.atTop (nhds |ξ.1 - (1 - ξ.2) * freeDensity d μ|) :=
        (hgu1.sub ((tendsto_const_nhds.sub hgu2).mul
          (hn_cont.continuousAt.tendsto.comp hu1))).abs
      exact le_of_tendsto hlim_abs hev_33
    have hev_dich : ∀ᶠ n : ℕ in Filter.atTop, (gu n).2 ≤ ν'' ∨ 1 - ν'' ≤ (gu n).2 := by
      filter_upwards [hev_K] with n hnK
      obtain ⟨μhn_star, htrans_n, _⟩ := h_thm_ν (u n).1 hnK U hU_thm T hT hT_thm
      -- `P((u n).1, ·)` is differentiable at `(u n).2`, so `(u n).2 ≠ μhn_star`
      have hdiff_snd : DifferentiableAt ℝ (fun y : ℝ => pressure d U T (u n).1 y) (u n).2 := by
        have hcomp : HasFDerivAt ((fun q : ℝ × ℝ => pressure d U T q.1 q.2) ∘ fun y : ℝ => ((u n).1, y))
            (((gu n).1 • ContinuousLinearMap.fst ℝ ℝ ℝ + (gu n).2 • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
              ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) (u n).2 :=
          (hfd n).comp (u n).2 ((hasFDerivAt_const (u n).1 (u n).2).prodMk (hasFDerivAt_id (u n).2))
        exact hcomp.differentiableAt
      have hne : (u n).2 ≠ μhn_star := fun heq => htrans_n.2.1 (heq ▸ hdiff_snd)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left
        exact htrans_n.2.2.1 (u n).2 hlt (gu n).2 (fun μh' => by
          have h := hsub_n n ((u n).1, μh'); dsimp at h; linarith)
      · right
        exact htrans_n.2.2.2 (u n).2 hgt (gu n).2 (fun μh' => by
          have h := hsub_n n ((u n).1, μh'); dsimp at h; linarith)
    -- Either `ξ.2 ≤ ν''` or `1 - ν'' ≤ ξ.2`
    by_cases hle : ξ.2 ≤ ν''
    · exact Or.inl ⟨hξ_sub, hle, hξ_33⟩
    · right
      refine ⟨hξ_sub, ?_, hξ_33⟩
      push_neg at hle
      have hev_gt : ∀ᶠ n : ℕ in Filter.atTop, ν'' < (gu n).2 :=
        hgu2.eventually (isOpen_Ioi.mem_nhds hle)
      have hev_ge : ∀ᶠ n : ℕ in Filter.atTop, 1 - ν'' ≤ (gu n).2 := by
        filter_upwards [hev_dich, hev_gt] with n hdich hgt
        exact hdich.resolve_left (not_le_of_gt hgt)
      exact ge_of_tendsto hgu2 hev_ge
  have hS₁_conv : Convex ℝ S₁ := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun q => ?_, ?_, ?_⟩
    · have hxq := hx.1 q; have hyq := hy.1 q
      have h1 := mul_le_mul_of_nonneg_left hxq ha
      have h2 := mul_le_mul_of_nonneg_left hyq hb
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have hidL : pressure d U T μ μh + (a * x.1 + b * y.1) * (q.1 - μ) +
          (a * x.2 + b * y.2) * (q.2 - μh) =
          a * (pressure d U T μ μh + x.1 * (q.1 - μ) + x.2 * (q.2 - μh)) +
          b * (pressure d U T μ μh + y.1 * (q.1 - μ) + y.2 * (q.2 - μh)) := by
        linear_combination -pressure d U T μ μh * hab
      have hidR : a * pressure d U T q.1 q.2 + b * pressure d U T q.1 q.2 =
          pressure d U T q.1 q.2 := by
        linear_combination pressure d U T q.1 q.2 * hab
      linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left hx.2.1 ha
      have h2 := mul_le_mul_of_nonneg_left hy.2.1 hb
      have hν : a * ν'' + b * ν'' = ν'' := by linear_combination ν'' * hab
      linarith
    · have h1 := abs_le.mp hx.2.2; have h2 := abs_le.mp hy.2.2
      have ha1 := mul_le_mul_of_nonneg_left h1.1 ha
      have ha2 := mul_le_mul_of_nonneg_left h1.2 ha
      have hb1 := mul_le_mul_of_nonneg_left h2.1 hb
      have hb2 := mul_le_mul_of_nonneg_left h2.2 hb
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have hid : (a * x.1 + b * y.1) - (1 - (a * x.2 + b * y.2)) * freeDensity d μ =
          a * (x.1 - (1 - x.2) * freeDensity d μ) + b * (y.1 - (1 - y.2) * freeDensity d μ) := by
        linear_combination freeDensity d μ * hab
      have hν : a * ν'' + b * ν'' = ν'' := by linear_combination ν'' * hab
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hS₂_conv : Convex ℝ S₂ := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun q => ?_, ?_, ?_⟩
    · have hxq := hx.1 q; have hyq := hy.1 q
      have h1 := mul_le_mul_of_nonneg_left hxq ha
      have h2 := mul_le_mul_of_nonneg_left hyq hb
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have hidL : pressure d U T μ μh + (a * x.1 + b * y.1) * (q.1 - μ) +
          (a * x.2 + b * y.2) * (q.2 - μh) =
          a * (pressure d U T μ μh + x.1 * (q.1 - μ) + x.2 * (q.2 - μh)) +
          b * (pressure d U T μ μh + y.1 * (q.1 - μ) + y.2 * (q.2 - μh)) := by
        linear_combination -pressure d U T μ μh * hab
      have hidR : a * pressure d U T q.1 q.2 + b * pressure d U T q.1 q.2 =
          pressure d U T q.1 q.2 := by
        linear_combination pressure d U T q.1 q.2 * hab
      linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left hx.2.1 ha
      have h2 := mul_le_mul_of_nonneg_left hy.2.1 hb
      have hν : a * (1 - ν'') + b * (1 - ν'') = 1 - ν'' := by linear_combination (1 - ν'') * hab
      linarith
    · have h1 := abs_le.mp hx.2.2; have h2 := abs_le.mp hy.2.2
      have ha1 := mul_le_mul_of_nonneg_left h1.1 ha
      have ha2 := mul_le_mul_of_nonneg_left h1.2 ha
      have hb1 := mul_le_mul_of_nonneg_left h2.1 hb
      have hb2 := mul_le_mul_of_nonneg_left h2.2 hb
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have hid : (a * x.1 + b * y.1) - (1 - (a * x.2 + b * y.2)) * freeDensity d μ =
          a * (x.1 - (1 - x.2) * freeDensity d μ) + b * (y.1 - (1 - y.2) * freeDensity d μ) := by
        linear_combination freeDensity d μ * hab
      have hν : a * ν'' + b * ν'' = ν'' := by linear_combination ν'' * hab
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hp_in_hull : p ∈ convexHull ℝ (S₁ ∪ S₂) := convexHull_mono hS_sub hp_hull
  rcases mem_convexHull_union_convex hS₁_conv hS₂_conv hp_in_hull with hp1 | hp2 | ⟨p₁, hp₁, p₂, hp₂, t, ht, hp_eq⟩
  · exfalso; linarith [hp1.2.1, hρ_bounds.1]
  · exfalso; linarith [hp2.2.1, hρ_bounds.2]
  · obtain ⟨hp₁_1, hp₁_2, hp₁_bdd, hp₁_f⟩ := subgrad_pressure_props hT (sys U T hT) (μ, μh) p₁ hp₁.1
    obtain ⟨hp₂_1, hp₂_2, hp₂_bdd, hp₂_f⟩ := subgrad_pressure_props hT (sys U T hT) (μ, μh) p₂ hp₂.1
    refine ⟨p₁, p₂, t, ht, hp₁_1, hp₁_2, hp₂_1, hp₂_2, hp₁_bdd, hp₂_bdd, hp_eq, ?_, ?_, ?_⟩
    · -- Distance from `p₁` to `(n_p, 0)`
      have h1 : |p₁.1 - n_p| ≤ ν / 2 := by
        have ha1 := abs_le.mp hp₁.2.2
        have ha2 := abs_le.mp hn_close
        have hn_bounds := hn_Ioo μ (hK_sub hμ_K)
        have h2 : p₁.2 * freeDensity d μ ≤ ν'' := by
          calc p₁.2 * freeDensity d μ ≤ ν'' * 1 :=
                mul_le_mul hp₁.2.1 (le_of_lt hn_bounds.2) (le_of_lt hn_bounds.1) (le_of_lt hν''_pos)
            _ = ν'' := mul_one _
        have h3 : 0 ≤ p₁.2 * freeDensity d μ := mul_nonneg hp₁_2.1 (le_of_lt hn_bounds.1)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hsq : (p₁.1 - n_p) ^ 2 + p₁.2 ^ 2 ≤ ν ^ 2 := by
        have h1sq : (p₁.1 - n_p) ^ 2 ≤ (ν / 2) ^ 2 := by
          rw [← sq_abs (p₁.1 - n_p)]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have h2sq : p₁.2 ^ 2 ≤ (ν / 8) ^ 2 :=
          pow_le_pow_left₀ hp₁_2.1 (le_trans hp₁.2.1 hν''_le_ν8) 2
        have hfrac : (ν / 2) ^ 2 + (ν / 8) ^ 2 ≤ ν ^ 2 := by
          have : ν ^ 2 - ((ν / 2) ^ 2 + (ν / 8) ^ 2) = (47 / 64 : ℝ) * ν ^ 2 := by ring
          have hnn : 0 ≤ (47 / 64 : ℝ) * ν ^ 2 := by positivity
          linarith
        linarith
      calc Real.sqrt ((p₁.1 - n_p) ^ 2 + p₁.2 ^ 2)
          ≤ Real.sqrt (ν ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ν := Real.sqrt_sq (le_of_lt hν_pos)
    · -- Distance from `p₂` to `(0, 1)`
      have hn_bounds := hn_Ioo μ (hK_sub hμ_K)
      have h1 : p₂.1 ≤ 2 * ν'' := by
        have ha1 := (abs_le.mp hp₂.2.2).2
        have h2 : (1 - p₂.2) * freeDensity d μ ≤ ν'' := by
          calc (1 - p₂.2) * freeDensity d μ ≤ ν'' * 1 :=
                mul_le_mul (by linarith [hp₂.2.1]) (le_of_lt hn_bounds.2)
                  (le_of_lt hn_bounds.1) (le_of_lt hν''_pos)
            _ = ν'' := mul_one _
        linarith
      have hsq : p₂.1 ^ 2 + (p₂.2 - 1) ^ 2 ≤ ν ^ 2 := by
        have h1sq : p₂.1 ^ 2 ≤ (ν / 4) ^ 2 :=
          pow_le_pow_left₀ hp₂_1.1 (by linarith : p₂.1 ≤ ν / 4) 2
        have h2sq : (p₂.2 - 1) ^ 2 ≤ (ν / 8) ^ 2 := by
          have habs : |p₂.2 - 1| ≤ ν / 8 := abs_le.mpr ⟨by linarith [hp₂.2.1], by linarith [hp₂_2.2]⟩
          rw [← sq_abs (p₂.2 - 1)]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        have hfrac : (ν / 4) ^ 2 + (ν / 8) ^ 2 ≤ ν ^ 2 := by
          have : ν ^ 2 - ((ν / 4) ^ 2 + (ν / 8) ^ 2) = (59 / 64 : ℝ) * ν ^ 2 := by ring
          have hnn : 0 ≤ (59 / 64 : ℝ) * ν ^ 2 := by positivity
          linarith
        linarith
      calc Real.sqrt (p₂.1 ^ 2 + (p₂.2 - 1) ^ 2)
          ≤ Real.sqrt (ν ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ν := Real.sqrt_sq (le_of_lt hν_pos)
    · -- Affineness of `freeEnergy` on `[p₁, p₂]`
      intro θ hθ
      let qθ : ℝ × ℝ := ((1 - θ) * p₁.1 + θ * p₂.1, (1 - θ) * p₁.2 + θ * p₂.2)
      have hqθ_sub : IsSubgrad2 (fun q : ℝ × ℝ => pressure d U T q.1 q.2) (μ, μh) qθ := by
        intro q
        have h1 := mul_le_mul_of_nonneg_left (hp₁.1 q) (show 0 ≤ 1 - θ by linarith [hθ.2])
        have h2 := mul_le_mul_of_nonneg_left (hp₂.1 q) hθ.1
        dsimp [qθ] at h1 h2 ⊢
        linarith
      have hqθ_f := (subgrad_pressure_props hT (sys U T hT) (μ, μh) qθ hqθ_sub).2.2.2
      dsimp [qθ] at hqθ_f
      rw [hqθ_f, hp₁_f, hp₂_f]
      ring


-- BEGIN THEOREM 1.3 & EQ 1.3

/-! ### Private Helpers for Theorem 1.3(a), Theorem 1.3(b), and Equation (1.3) -/

private lemma repulsion_ge_mono {U : Repulsion} {a b : ℝ} (hab : a ≤ b) (h : U.ge b) : U.ge a := by
  cases U with
  | finite u => exact le_trans hab h
  | infinite => trivial

private lemma liminf_ge_of_eventually_ge {β : Type*} {f : Filter β} [f.NeBot]
    {u : β → ℝ} {lo hi : ℝ}
    (hlo : ∀ᶠ n in f, lo ≤ u n) (hhi : ∀ᶠ n in f, u n ≤ hi) :
    lo ≤ Filter.liminf u f :=
  Filter.le_liminf_of_le (Filter.isBoundedUnder_of_eventually_le hhi).isCoboundedUnder_ge hlo

private lemma liminf_le_of_eventually_le {β : Type*} {f : Filter β} [f.NeBot]
    {u : β → ℝ} {lo hi : ℝ}
    (hlo : ∀ᶠ n in f, lo ≤ u n) (hhi : ∀ᶠ n in f, u n ≤ hi) :
    Filter.liminf u f ≤ hi :=
  Filter.liminf_le_of_le (Filter.isBoundedUnder_of_eventually_ge hlo) fun _b hb =>
    let ⟨_n, hbn, hnhi⟩ := (hb.and hhi).exists
    le_trans hbn hnhi

private lemma convexOn_Ioo_exists_subgrad {a b : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioo a b) f) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    ∃ m : ℝ, ∀ y ∈ Set.Ioo a b, f x + m * (y - x) ≤ f y := by
  let S : Set ℝ := {s : ℝ | ∃ y ∈ Set.Ioo a x, s = (f x - f y) / (x - y)}
  have hy₀ : (a + x) / 2 ∈ Set.Ioo a x := ⟨by linarith [hx.1], by linarith [hx.1]⟩
  have hne : S.Nonempty := ⟨(f x - f ((a + x) / 2)) / (x - (a + x) / 2), (a + x) / 2, hy₀, rfl⟩
  have hz₀_ab : (x + b) / 2 ∈ Set.Ioo a b := ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
  have hxz₀ : x < (x + b) / 2 := by linarith [hx.2]
  have hbdd : BddAbove S := by
    refine ⟨(f ((x + b) / 2) - f x) / ((x + b) / 2 - x), ?_⟩
    rintro s ⟨y, hy, rfl⟩
    have hy_ab : y ∈ Set.Ioo a b := ⟨hy.1, lt_trans hy.2 hx.2⟩
    exact hf.slope_mono_adjacent hy_ab hz₀_ab hy.2 hxz₀
  refine ⟨sSup S, fun y hy => ?_⟩
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · have hmem : (f x - f y) / (x - y) ∈ S := ⟨y, ⟨hy.1, hlt⟩, rfl⟩
    have hle : (f x - f y) / (x - y) ≤ sSup S := le_csSup hbdd hmem
    have hpos : 0 < x - y := sub_pos.mpr hlt
    have hmul : f x - f y ≤ sSup S * (x - y) := (div_le_iff₀ hpos).mp hle
    linarith
  · linarith
  · have hle : sSup S ≤ (f y - f x) / (y - x) := by
      refine csSup_le hne ?_
      rintro s ⟨y', hy', rfl⟩
      have hy'_ab : y' ∈ Set.Ioo a b := ⟨hy'.1, lt_trans hy'.2 hx.2⟩
      exact hf.slope_mono_adjacent hy'_ab hy hy'.2 hgt
    have hpos : 0 < y - x := sub_pos.mpr hgt
    have hmul : sSup S * (y - x) ≤ f y - f x := (le_div_iff₀ hpos).mp hle
    linarith

private lemma convexOn_univ_exists_subgrad {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x : ℝ) :
    ∃ m : ℝ, ∀ y : ℝ, f x + m * (y - x) ≤ f y := by
  let S : Set ℝ := {s : ℝ | ∃ y < x, s = (f x - f y) / (x - y)}
  have hne : S.Nonempty := ⟨(f x - f (x - 1)) / (x - (x - 1)), x - 1, by linarith, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨(f (x + 1) - f x) / ((x + 1) - x), ?_⟩
    rintro s ⟨y, hy, rfl⟩
    exact hf.slope_mono_adjacent (Set.mem_univ y) (Set.mem_univ (x + 1)) hy (by linarith)
  refine ⟨sSup S, fun y => ?_⟩
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · have hmem : (f x - f y) / (x - y) ∈ S := ⟨y, hlt, rfl⟩
    have hle : (f x - f y) / (x - y) ≤ sSup S := le_csSup hbdd hmem
    have hmul : f x - f y ≤ sSup S * (x - y) := (div_le_iff₀ (sub_pos.mpr hlt)).mp hle
    linarith
  · linarith
  · have hle : sSup S ≤ (f y - f x) / (y - x) := by
      refine csSup_le hne ?_
      rintro s ⟨y', hy', rfl⟩
      exact hf.slope_mono_adjacent (Set.mem_univ y') (Set.mem_univ y) hy' hgt
    have hmul : sSup S * (y - x) ≤ f y - f x := (le_div_iff₀ (sub_pos.mpr hgt)).mp hle
    linarith

private lemma isTransitionPoint_mono {d : ℕ} {U : Repulsion} {T μ ν₁ ν₂ μh_star : ℝ}
    (hν : ν₁ ≤ ν₂) (h : IsTransitionPoint d U T μ ν₁ μh_star) :
    IsTransitionPoint d U T μ ν₂ μh_star :=
  ⟨le_trans h.1 hν, h.2.1,
    fun μh hlt r_h hr => le_trans (h.2.2.1 μh hlt r_h hr) hν,
    fun μh hgt r_h hr => le_trans (by linarith) (h.2.2.2 μh hgt r_h hr)⟩

private lemma finitePressure_mono_lip {d L : ℕ} [NeZero L] (U : Repulsion) (T : ℝ) (hT : 0 < T)
    (μ x y : ℝ) (hxy : x ≤ y) :
    finitePressure d L U T μ x ≤ finitePressure d L U T μ y ∧
    finitePressure d L U T μ y ≤ finitePressure d L U T μ x + (y - x) := by
  let N : ℝ := ((L ^ d : ℕ) : ℝ)
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (pow_pos hL_pos d)
  have hTN_nonneg : 0 ≤ T / N := div_nonneg hT.le hN_pos.le
  let Z (z : ℝ) : ℝ :=
    ∑ W : Finset (Torus d L), Real.exp (z * (W.card : ℝ) / T + fermionLogZ d L U T μ W)
  have hUniv_ne : (Finset.univ : Finset (Finset (Torus d L))).Nonempty := ⟨∅, Finset.mem_univ _⟩
  have hZ_pos (z : ℝ) : 0 < Z z := Finset.sum_pos (fun _ _ => Real.exp_pos _) hUniv_ne
  have hcard_le (W : Finset (Torus d L)) : (W.card : ℝ) ≤ N := by
    have h1 : W.card ≤ (Finset.univ : Finset (Torus d L)).card :=
      Finset.card_le_card (Finset.subset_univ W)
    have h2 : (Finset.univ : Finset (Torus d L)).card = L ^ d := by simp [Torus]
    exact Nat.cast_le.mpr (h2 ▸ h1)
  constructor
  · have hZ_le : Z x ≤ Z y := by
      refine Finset.sum_le_sum fun W _ => Real.exp_le_exp.mpr ?_
      have hmul : x * (W.card : ℝ) ≤ y * (W.card : ℝ) :=
        mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg _)
      have hdiv : x * (W.card : ℝ) / T ≤ y * (W.card : ℝ) / T :=
        div_le_div_of_nonneg_right hmul hT.le
      linarith
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (hZ_pos x) hZ_le) hTN_nonneg
  · have hZ_upper : Z y ≤ Real.exp ((y - x) * N / T) * Z x := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun W _ => ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hmul : (y - x) * (W.card : ℝ) ≤ (y - x) * N :=
        mul_le_mul_of_nonneg_left (hcard_le W) (sub_nonneg.mpr hxy)
      have hdiv : (y - x) * (W.card : ℝ) / T ≤ (y - x) * N / T :=
        div_le_div_of_nonneg_right hmul hT.le
      have hsplit : y * (W.card : ℝ) / T = x * (W.card : ℝ) / T + (y - x) * (W.card : ℝ) / T := by
        ring
      linarith
    have hlog : Real.log (Z y) ≤ (y - x) * N / T + Real.log (Z x) := by
      calc
        Real.log (Z y) ≤ Real.log (Real.exp ((y - x) * N / T) * Z x) :=
          Real.log_le_log (hZ_pos y) hZ_upper
        _ = (y - x) * N / T + Real.log (Z x) := by
          rw [Real.log_mul (Real.exp_pos _).ne' (hZ_pos x).ne', Real.log_exp]
    have hmul : (T / N) * Real.log (Z y) ≤ (T / N) * ((y - x) * N / T + Real.log (Z x)) :=
      mul_le_mul_of_nonneg_left hlog hTN_nonneg
    have hident :
        (T / N) * ((y - x) * N / T + Real.log (Z x)) =
          (T / N) * Real.log (Z x) + (y - x) := by
      have hTne : T ≠ 0 := hT.ne'
      have hNne : N ≠ 0 := hN_pos.ne'
      field_simp <;> ring
    rw [hident] at hmul
    exact hmul

private lemma finitePressure_abs_sub_le {d L : ℕ} [NeZero L] (U : Repulsion) (T : ℝ) (hT : 0 < T)
    (μ x y : ℝ) :
    |finitePressure d L U T μ x - finitePressure d L U T μ y| ≤ |x - y| := by
  rcases le_total x y with hxy | hyx
  · obtain ⟨h1, h2⟩ := finitePressure_mono_lip (d := d) (L := L) U T hT μ x y hxy
    rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy), abs_le]
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨h1, h2⟩ := finitePressure_mono_lip (d := d) (L := L) U T hT μ y x hyx
    rw [abs_of_nonneg (sub_nonneg.mpr hyx), abs_le]
    exact ⟨by linarith, by linarith⟩

private lemma pressure_mono_lip {d : ℕ} {U : Repulsion} {T : ℝ} (hT : 0 < T)
    (sys : InfiniteSystemInput d U T hT) (μ x y : ℝ) (hxy : x ≤ y) :
    pressure d U T μ x ≤ pressure d U T μ y ∧
    pressure d U T μ y ≤ pressure d U T μ x + (y - x) := by
  have hx := sys.pressure_tendsto μ x
  have hy := sys.pressure_tendsto μ y
  constructor
  · refine le_of_tendsto_of_tendsto hx hy ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with L hL
    letI : NeZero L := neZeroOfThreeLe hL
    simpa [finitePressureNat, hL] using
      (finitePressure_mono_lip (d := d) (L := L) U T hT μ x y hxy).1
  · refine le_of_tendsto_of_tendsto hy (hx.add tendsto_const_nhds) ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with L hL
    letI : NeZero L := neZeroOfThreeLe hL
    simpa [finitePressureNat, hL] using
      (finitePressure_mono_lip (d := d) (L := L) U T hT μ x y hxy).2

private lemma pressure_abs_sub_le {d : ℕ} {U : Repulsion} {T : ℝ} (hT : 0 < T)
    (sys : InfiniteSystemInput d U T hT) (μ x y : ℝ) :
    |pressure d U T μ x - pressure d U T μ y| ≤ |x - y| := by
  rcases le_total x y with hxy | hyx
  · obtain ⟨h1, h2⟩ := pressure_mono_lip hT sys μ x y hxy
    rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy), abs_le]
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨h1, h2⟩ := pressure_mono_lip hT sys μ y x hyx
    rw [abs_of_nonneg (sub_nonneg.mpr hyx), abs_le]
    exact ⟨by linarith, by linarith⟩

private lemma pressure_convex_muh {d : ℕ} {U : Repulsion} {T : ℝ} (hT : 0 < T)
    (sys : InfiniteSystemInput d U T hT) (μ : ℝ) :
    ConvexOn ℝ Set.univ (fun μh : ℝ => pressure d U T μ μh) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  refine le_of_tendsto_of_tendsto (sys.pressure_tendsto μ (a * x + b * y))
    ((tendsto_const_nhds.mul (sys.pressure_tendsto μ x)).add
      (tendsto_const_nhds.mul (sys.pressure_tendsto μ y))) ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with L hL
  letI : NeZero L := neZeroOfThreeLe hL
  have hconv := (finitePressure_convex (d := d) (L := L) hL U T hT).2
    (Set.mem_univ (μ, x)) (Set.mem_univ (μ, y)) ha hb hab
  have hμ : a * μ + b * μ = μ := by linear_combination μ * hab
  simpa [finitePressureNat, hL, smul_eq_mul, hμ] using hconv

private lemma pressure_uniform_Icc {d : ℕ} {U : Repulsion} {T : ℝ} (hT : 0 < T)
    (sys : InfiniteSystemInput d U T hT) (μ a b ε : ℝ) (hab : a ≤ b) (hε : 0 < ε) :
    ∀ᶠ (L : ℕ) in Filter.atTop, ∀ (hL : 3 ≤ L),
      letI : NeZero L := neZeroOfThreeLe hL
      ∀ x ∈ Set.Icc a b, |finitePressure d L U T μ x - pressure d U T μ x| ≤ ε := by
  let m : ℕ := Nat.floor ((b - a) / (ε / 3)) + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hstep_lt : (b - a) / (m : ℝ) < ε / 3 := by
    have hlt : (b - a) / (ε / 3) < (m : ℝ) := by
      dsimp [m]
      push_cast
      exact Nat.lt_floor_add_one _
    have hε3 : 0 < ε / 3 := by linarith
    have h1 : b - a < (m : ℝ) * (ε / 3) := (div_lt_iff₀ hε3).mp hlt
    exact (div_lt_iff₀ hm_pos).mpr (by linarith)
  let step : ℝ := (b - a) / (m : ℝ)
  have hstep_nonneg : 0 ≤ step := div_nonneg (sub_nonneg.mpr hab) hm_pos.le
  let grid (i : ℕ) : ℝ := a + (i : ℝ) * step
  have hev_grid : ∀ᶠ (L : ℕ) in Filter.atTop,
      ∀ i ∈ Finset.range (m + 1),
        |finitePressureNat d L U T μ (grid i) - pressure d U T μ (grid i)| < ε / 3 := by
    rw [Finset.eventually_all]
    intro i _
    have hlim := Metric.tendsto_nhds.mp (sys.pressure_tendsto μ (grid i)) (ε / 3) (by linarith)
    refine hlim.mono fun L hL => ?_
    simpa [Real.dist_eq] using hL
  filter_upwards [Filter.eventually_ge_atTop 3, hev_grid] with L hL3 hgrid hL x hx
  letI : NeZero L := neZeroOfThreeLe hL
  by_cases hba : b = a
  · have hxa : x = a := le_antisymm (hba ▸ hx.2) hx.1
    have h0 : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
    have hg0 : grid 0 = a := by simp [grid]
    have hlt := hgrid 0 h0
    rw [hxa, ← hg0]
    have hlt' : |finitePressure d L U T μ (grid 0) - pressure d U T μ (grid 0)| < ε / 3 := by
      simpa [finitePressureNat, hL] using hlt
    linarith
  · have hab_lt : a < b := lt_of_le_of_ne hab (Ne.symm hba)
    have hstep_pos : 0 < step := div_pos (sub_pos.mpr hab_lt) hm_pos
    let i : ℕ := Nat.floor ((x - a) / step)
    have hratio_nonneg : 0 ≤ (x - a) / step := div_nonneg (sub_nonneg.mpr hx.1) hstep_pos.le
    have hratio_le : (x - a) / step ≤ (m : ℝ) := by
      have h1 : (x - a) / step ≤ (b - a) / step :=
        div_le_div_of_nonneg_right (by linarith [hx.2]) hstep_pos.le
      have h2 : (b - a) / step = (m : ℝ) := by
        dsimp [step]
        have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab_lt).ne'
        have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
        field_simp
      linarith
    have hi_le : i ≤ m := Nat.floor_le_of_le hratio_le
    have hi_mem : i ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le)
    have hdist_i : |x - grid i| ≤ step := by
      have hfl_le : (i : ℝ) ≤ (x - a) / step := Nat.floor_le hratio_nonneg
      have hfl_lt : (x - a) / step < (i : ℝ) + 1 := Nat.lt_floor_add_one _
      have hmul1 : (i : ℝ) * step ≤ x - a := (le_div_iff₀ hstep_pos).mp hfl_le
      have hmul2 : x - a < ((i : ℝ) + 1) * step := (div_lt_iff₀ hstep_pos).mp hfl_lt
      rw [abs_le]
      dsimp [grid]
      exact ⟨by linarith, by linarith⟩
    have hPL_lip := finitePressure_abs_sub_le (d := d) (L := L) U T hT μ x (grid i)
    have hP_lip := pressure_abs_sub_le hT sys μ (grid i) x
    have hP_lip' : |pressure d U T μ (grid i) - pressure d U T μ x| ≤ |x - grid i| := by
      simpa [abs_sub_comm] using hP_lip
    have hmid : |finitePressure d L U T μ (grid i) - pressure d U T μ (grid i)| < ε / 3 := by
      simpa [finitePressureNat, hL] using hgrid i hi_mem
    have htri :
        |finitePressure d L U T μ x - pressure d U T μ x| ≤
          |finitePressure d L U T μ x - finitePressure d L U T μ (grid i)| +
          |finitePressure d L U T μ (grid i) - pressure d U T μ (grid i)| +
          |pressure d U T μ (grid i) - pressure d U T μ x| := by
      have h1 := abs_add_le
        (finitePressure d L U T μ x - finitePressure d L U T μ (grid i))
        (finitePressure d L U T μ (grid i) - pressure d U T μ x)
      have h2 := abs_add_le
        (finitePressure d L U T μ (grid i) - pressure d U T μ (grid i))
        (pressure d U T μ (grid i) - pressure d U T μ x)
      have heq1 :
          (finitePressure d L U T μ x - finitePressure d L U T μ (grid i)) +
            (finitePressure d L U T μ (grid i) - pressure d U T μ x) =
            finitePressure d L U T μ x - pressure d U T μ x := by ring
      have heq2 :
          (finitePressure d L U T μ (grid i) - pressure d U T μ (grid i)) +
            (pressure d U T μ (grid i) - pressure d U T μ x) =
            finitePressure d L U T μ (grid i) - pressure d U T μ x := by ring
      rw [heq1] at h1
      rw [heq2] at h2
      linarith
    linarith [hstep_lt, hdist_i, hPL_lip, hP_lip', hmid, htri]

private lemma heavyDensityFinite_mem_t13 {d L : ℕ} [NeZero L] {U : Repulsion} (f : State d L U) :
    heavyDensityFinite f ∈ Set.Icc (0 : ℝ) 1 := by
  let N : ℝ := ((L ^ d : ℕ) : ℝ)
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (pow_pos hL_pos d)
  constructor
  · exact div_nonneg
      (Finset.sum_nonneg fun W _ => mul_nonneg (f.heavyLaw_nonneg W) (Nat.cast_nonneg _))
      hN_pos.le
  · refine (div_le_one hN_pos).mpr ?_
    calc
      ∑ W : Finset (Torus d L), f.heavyLaw W * (W.card : ℝ)
        ≤ ∑ W : Finset (Torus d L), f.heavyLaw W * N := by
          refine Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left ?_ (f.heavyLaw_nonneg W)
          have h1 : W.card ≤ (Finset.univ : Finset (Torus d L)).card :=
            Finset.card_le_card (Finset.subset_univ W)
          have h2 : (Finset.univ : Finset (Torus d L)).card = L ^ d := by simp [Torus]
          exact Nat.cast_le.mpr (h2 ▸ h1)
      _ = (∑ W : Finset (Torus d L), f.heavyLaw W) * N := (Finset.sum_mul _ _ _).symm
      _ = N := by rw [f.heavyLaw_sum, one_mul]

private lemma freeEnergyFunc_muh_shift {d L : ℕ} [NeZero L] (U : Repulsion) (T μ μh₁ μh₂ : ℝ)
    (f : State d L U) :
    freeEnergyFunc d L U T μ μh₂ f =
      freeEnergyFunc d L U T μ μh₁ f -
        (μh₂ - μh₁) * heavyDensityFinite f * ((L ^ d : ℕ) : ℝ) := by
  let N : ℝ := ((L ^ d : ℕ) : ℝ)
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hN_ne : N ≠ 0 := (Nat.cast_pos.mpr (pow_pos hL_pos d)).ne'
  have hdens :
      heavyDensityFinite f * N = ∑ W : Finset (Torus d L), f.heavyLaw W * (W.card : ℝ) := by
    dsimp [heavyDensityFinite, N]
    exact div_mul_cancel₀ _ hN_ne
  dsimp [freeEnergyFunc]
  rw [mul_assoc, hdens, Finset.mul_sum]
  have hsum :
      (∑ W : Finset (Torus d L),
        f.heavyLaw W * (elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) - μh₂ * (W.card : ℝ))) =
      (∑ W : Finset (Torus d L),
        f.heavyLaw W * (elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) - μh₁ * (W.card : ℝ))) -
      ∑ W : Finset (Torus d L), (μh₂ - μh₁) * (f.heavyLaw W * (W.card : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun W _ => ?_
    ring
  rw [hsum]
  ring

private lemma leaf_master_inequality {d L s k M : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 2 ≤ k) (U : Repulsion) (T μ μL b φ K_pay errL δk : ℝ) (hT : 0 < T)
    (h61 :
      have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
      ∀ (lam : Leaf d s k L) (g : State d L U),
        (∀ W : Finset (Torus d L), 0 < g.heavyLaw W → leafOf hk0 M b W = lam) →
        φ * ((L ^ d : ℕ) : ℝ) + K_pay * (payCount hk0 lam : ℝ) - errL * ((L ^ d : ℕ) : ℝ) ≤
          freeEnergyFunc d L U T μ μL g)
    (h71 :
      have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
      letI := Classical.decEq (Leaf d s k L)
      let allLeaves : Finset (Leaf d s k L) := Finset.univ.image (leafOf hk0 M b)
      Real.log (∑ lam ∈ allLeaves, Real.exp (-(K_pay / (2 * T)) * (payCount hk0 lam : ℝ))) ≤
        Real.log 2 + δk * ((L ^ d : ℕ) : ℝ))
    (f : State d L U) :
    have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
    φ * ((L ^ d : ℕ) : ℝ) +
        (K_pay / 2) *
          (∑ W : Finset (Torus d L),
            f.heavyLaw W * (payCount hk0 (leafOf (s := s) hk0 M b W) : ℝ)) -
        errL * ((L ^ d : ℕ) : ℝ) - T * Real.log 2 - T * δk * ((L ^ d : ℕ) : ℝ) ≤
      freeEnergyFunc d L U T μ μL f := by
  have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
  letI := Classical.decEq (Leaf d s k L)
  let N : ℝ := ((L ^ d : ℕ) : ℝ)
  let allLeaves : Finset (Leaf d s k L) := Finset.univ.image (leafOf (s := s) hk0 M b)
  have hall_ne : allLeaves.Nonempty :=
    ⟨leafOf (s := s) hk0 M b ∅, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let p (lam : Leaf d s k L) : ℝ :=
    ∑ W : Finset (Torus d L), if leafOf (s := s) hk0 M b W = lam then f.heavyLaw W else 0
  have hp0 : ∀ lam ∈ allLeaves, 0 ≤ p lam := fun lam _ =>
    Finset.sum_nonneg fun W _ => by
      split_ifs
      · exact f.heavyLaw_nonneg W
      · exact le_rfl
  have hmem_leaf (W : Finset (Torus d L)) : leafOf (s := s) hk0 M b W ∈ allLeaves :=
    Finset.mem_image_of_mem _ (Finset.mem_univ W)
  have hp1 : ∑ lam ∈ allLeaves, p lam = 1 := by
    dsimp [p]
    rw [Finset.sum_comm]
    calc
      ∑ W : Finset (Torus d L),
          ∑ lam ∈ allLeaves, (if leafOf (s := s) hk0 M b W = lam then f.heavyLaw W else 0)
        = ∑ W : Finset (Torus d L), f.heavyLaw W := by
            refine Finset.sum_congr rfl fun W _ => ?_
            simp [hmem_leaf W]
      _ = 1 := f.heavyLaw_sum
  have hpay_sum :
      ∑ lam ∈ allLeaves, p lam * (payCount hk0 lam : ℝ) =
        ∑ W : Finset (Torus d L),
          f.heavyLaw W * (payCount hk0 (leafOf (s := s) hk0 M b W) : ℝ) := by
    dsimp [p]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W _ => ?_
    have : (∑ lam ∈ allLeaves,
        (if leafOf (s := s) hk0 M b W = lam then f.heavyLaw W else 0) * (payCount hk0 lam : ℝ)) =
        ∑ lam ∈ allLeaves,
          if leafOf (s := s) hk0 M b W = lam then
            f.heavyLaw W * (payCount hk0 (leafOf (s := s) hk0 M b W) : ℝ)
          else 0 := by
      refine Finset.sum_congr rfl fun lam _ => ?_
      split_ifs with h
      · rw [h]
      · simp
    rw [this]
    simp [hmem_leaf W]
  let eW (W : Finset (Torus d L)) : ℝ :=
    elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) - μL * (W.card : ℝ)
  let F_fiber (lam : Leaf d s k L) : ℝ :=
    ∑ W : Finset (Torus d L),
      if leafOf hk0 M b W = lam then f.heavyLaw W * (eW W + T * Real.log (f.heavyLaw W)) else 0
  have hF_decomp : freeEnergyFunc d L U T μ μL f = ∑ lam ∈ allLeaves, F_fiber lam := by
    dsimp [F_fiber]
    rw [Finset.sum_comm]
    have h1 :
        (∑ W : Finset (Torus d L),
          ∑ lam ∈ allLeaves,
            if leafOf hk0 M b W = lam then
              f.heavyLaw W * (eW W + T * Real.log (f.heavyLaw W))
            else 0) =
        ∑ W : Finset (Torus d L), f.heavyLaw W * (eW W + T * Real.log (f.heavyLaw W)) := by
      refine Finset.sum_congr rfl fun W _ => ?_
      simp [hmem_leaf W]
    rw [h1]
    dsimp [freeEnergyFunc, shannonEnt, eW]
    rw [mul_neg, sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun W _ => ?_
    ring
  let E (lam : Leaf d s k L) : ℝ := φ * N + (K_pay / 2) * (payCount hk0 lam : ℝ) - errL * N
  have hfiber_lb :
      ∀ lam ∈ allLeaves,
        (K_pay / 2) * (p lam * (payCount hk0 lam : ℝ)) +
          p lam * (E lam + T * Real.log (p lam)) ≤ F_fiber lam := by
    intro lam hlam
    rcases eq_or_lt_of_le (hp0 lam hlam) with hp_zero | hp_pos
    · have hpz : p lam = 0 := hp_zero.symm
      have hW_zero :
          ∀ W : Finset (Torus d L), leafOf (s := s) hk0 M b W = lam → f.heavyLaw W = 0 := by
        have hnonneg :
            ∀ W ∈ (Finset.univ : Finset (Finset (Torus d L))),
              0 ≤ (if leafOf (s := s) hk0 M b W = lam then f.heavyLaw W else 0) := by
          intro W _
          split_ifs
          · exact f.heavyLaw_nonneg W
          · exact le_rfl
        have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hpz
        intro W hW
        have h := hall0 W (Finset.mem_univ W)
        simpa [hW] using h
      have hFf0 : F_fiber lam = 0 := by
        refine Finset.sum_eq_zero fun W _ => ?_
        split_ifs with hW
        · simp [hW_zero W hW]
        · rfl
      simp [hpz, hFf0]
    · let g : State d L U :=
        { heavyLaw := fun W => if leafOf hk0 M b W = lam then f.heavyLaw W / p lam else 0
          heavyLaw_nonneg := fun W => by
            split_ifs
            · exact div_nonneg (f.heavyLaw_nonneg W) hp_pos.le
            · exact le_rfl
          heavyLaw_sum := by
            have : (∑ W : Finset (Torus d L),
                if leafOf hk0 M b W = lam then f.heavyLaw W / p lam else 0) =
                p lam / p lam := by
              dsimp [p]
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun W _ => ?_
              split_ifs <;> simp
            rw [this, div_self hp_pos.ne']
          dm := f.dm
          dm_admissible := f.dm_admissible }
      have hg_supp : ∀ W : Finset (Torus d L), 0 < g.heavyLaw W → leafOf hk0 M b W = lam := by
        intro W hW
        dsimp [g] at hW
        by_contra hne
        simp [hne] at hW
      have hg_lb := h61 lam g hg_supp
      have hFg_eq :
          F_fiber lam = p lam * freeEnergyFunc d L U T μ μL g + p lam * (T * Real.log (p lam)) := by
        have hFg :
            freeEnergyFunc d L U T μ μL g =
              ∑ W : Finset (Torus d L), g.heavyLaw W * (eW W + T * Real.log (g.heavyLaw W)) := by
          dsimp [freeEnergyFunc, shannonEnt, g, eW]
          rw [mul_neg, sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun W _ => ?_
          ring
        rw [hFg, Finset.mul_sum]
        have hp_expand :
            p lam * (T * Real.log (p lam)) =
              ∑ W : Finset (Torus d L),
                (if leafOf hk0 M b W = lam then f.heavyLaw W else 0) * (T * Real.log (p lam)) := by
          dsimp [p]
          rw [Finset.sum_mul]
        rw [hp_expand, ← Finset.sum_add_distrib]
        dsimp [F_fiber, g]
        refine Finset.sum_congr rfl fun W _ => ?_
        split_ifs with hW
        · by_cases hfW : f.heavyLaw W = 0
          · simp [hfW]
          · have hmul_cancel : p lam * (f.heavyLaw W / p lam) = f.heavyLaw W :=
              mul_div_cancel₀ _ hp_pos.ne'
            have hlog_add :
                Real.log (f.heavyLaw W / p lam) + Real.log (p lam) = Real.log (f.heavyLaw W) := by
              rw [← Real.log_mul (div_ne_zero hfW hp_pos.ne') hp_pos.ne',
                div_mul_cancel₀ _ hp_pos.ne']
            calc
              f.heavyLaw W * (eW W + T * Real.log (f.heavyLaw W))
                = f.heavyLaw W *
                    (eW W + T * (Real.log (f.heavyLaw W / p lam) + Real.log (p lam))) := by
                    rw [hlog_add]
              _ = f.heavyLaw W * (eW W + T * Real.log (f.heavyLaw W / p lam)) +
                    f.heavyLaw W * (T * Real.log (p lam)) := by ring
              _ = p lam * ((f.heavyLaw W / p lam) *
                    (eW W + T * Real.log (f.heavyLaw W / p lam))) +
                    f.heavyLaw W * (T * Real.log (p lam)) := by
                    rw [← mul_assoc (p lam), hmul_cancel]
        · ring
      rw [hFg_eq]
      have hmul_lb :
          p lam * (φ * N + K_pay * (payCount hk0 lam : ℝ) - errL * N) ≤
            p lam * freeEnergyFunc d L U T μ μL g :=
        mul_le_mul_of_nonneg_left hg_lb hp_pos.le
      dsimp [E]
      linarith
  have hsum_lb := Finset.sum_le_sum hfiber_lb
  rw [← hF_decomp, Finset.sum_add_distrib, ← Finset.mul_sum, hpay_sum] at hsum_lb
  have hgibbs := gibbs_variational_finset allLeaves hall_ne p E hp0 hp1 T hT
  have hZ_ne :
      (∑ lam ∈ allLeaves, Real.exp (-(K_pay / (2 * T)) * (payCount hk0 lam : ℝ))) ≠ 0 :=
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) hall_ne).ne'
  have hexp_factor :
      (∑ lam ∈ allLeaves, Real.exp (-E lam / T)) =
        Real.exp (-(φ * N - errL * N) / T) *
          ∑ lam ∈ allLeaves, Real.exp (-(K_pay / (2 * T)) * (payCount hk0 lam : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [← Real.exp_add]
    congr 1
    dsimp [E]
    have hTne : T ≠ 0 := hT.ne'
    field_simp <;> ring
  have hlog_ub :
      -T * Real.log (∑ lam ∈ allLeaves, Real.exp (-E lam / T)) ≥
        φ * N - errL * N - T * Real.log 2 - T * δk * N := by
    rw [hexp_factor, Real.log_mul (Real.exp_pos _).ne' hZ_ne, Real.log_exp]
    have hTne : T ≠ 0 := hT.ne'
    have h1 : -T * (-(φ * N - errL * N) / T) = φ * N - errL * N := by
      field_simp <;> ring
    have h2 :
        T * Real.log (∑ lam ∈ allLeaves, Real.exp (-(K_pay / (2 * T)) * (payCount hk0 lam : ℝ))) ≤
          T * (Real.log 2 + δk * N) :=
      mul_le_mul_of_nonneg_left h71 hT.le
    nlinarith [h1, h2]
  dsimp only [N] at hlog_ub
  linarith [hsum_lb, hgibbs, hlog_ub]

private lemma levelSide_ge_self {s : ℕ} (hs : 1 ≤ s) : ∀ m : ℕ, s ≤ levelSide s m
  | 0 => le_rfl
  | 1 => le_rfl
  | j + 2 => by
      have ih := levelSide_ge_self hs (j + 1)
      have h1 : 1 ≤ levelSide s (j + 1) := le_trans hs ih
      dsimp [levelSide]
      rw [sq]
      exact le_trans ih (Nat.le_mul_of_pos_right _ h1)

private lemma levelSide_ge_idx {s : ℕ} (hs : 2 ≤ s) : ∀ m : ℕ, m ≤ levelSide s m
  | 0 => Nat.zero_le _
  | 1 => le_trans (by decide : 1 ≤ 2) hs
  | j + 2 => by
      have ih := levelSide_ge_idx hs (j + 1)
      have hge2 : 2 ≤ levelSide s (j + 1) :=
        le_trans hs (levelSide_ge_self (le_trans (by decide) hs) (j + 1))
      dsimp [levelSide]
      rw [sq]
      nlinarith

private lemma levelSide_dvd_succ (s : ℕ) : ∀ m : ℕ, levelSide s m ∣ levelSide s (m + 1)
  | 0 => dvd_refl s
  | j + 1 => ⟨levelSide s (j + 1), sq (levelSide s (j + 1))⟩

private lemma levelSide_dvd (s : ℕ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    levelSide s j₁ ∣ levelSide s j₂ := by
  induction h with
  | refl => exact dvd_refl _
  | @step m _ ih => exact dvd_trans ih (levelSide_dvd_succ s m)

private lemma levelSide_pos {s : ℕ} (hs : 1 ≤ s) (m : ℕ) : 0 < levelSide s m :=
  lt_of_lt_of_le Nat.zero_lt_one (le_trans hs (levelSide_ge_self hs m))

private lemma levelSide_mono {s : ℕ} (hs : 1 ≤ s) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    levelSide s j₁ ≤ levelSide s j₂ :=
  Nat.le_of_dvd (levelSide_pos hs j₂) (levelSide_dvd s h)

private def mkGridNeZero {s k L : ℕ} (hs : 1 ≤ s) (hL : 3 * levelSide s k ≤ L) :
    ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1)) := fun j => by
  have hj : j.val + 1 ≤ k := Nat.succ_le_of_lt j.isLt
  have hle : levelSide s (j.val + 1) ≤ levelSide s k := levelSide_mono hs hj
  have hpos : 0 < levelSide s (j.val + 1) := levelSide_pos hs (j.val + 1)
  have h3 : 3 ≤ L / levelSide s (j.val + 1) :=
    (Nat.le_div_iff_mul_le hpos).mpr (le_trans (Nat.mul_le_mul_left 3 hle) hL)
  exact neZeroOfThreeLe h3

private lemma zmod_val_add_int {L : ℕ} [NeZero L] (a : ZMod L) (z : ℤ)
    (h0 : 0 ≤ (a.val : ℤ) + z) (hL : (a.val : ℤ) + z < (L : ℤ)) :
    (a + (z : ZMod L)).val = ((a.val : ℤ) + z).toNat := by
  let n : ℕ := ((a.val : ℤ) + z).toNat
  have hn_eq : (n : ℤ) = (a.val : ℤ) + z := by omega
  have hn_lt : n < L := by omega
  have hcast : ((n : ℤ) : ZMod L) = (((a.val : ℤ) + z : ℤ) : ZMod L) := congrArg Int.cast hn_eq
  rw [Int.cast_natCast, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at hcast
  rw [← hcast]
  exact ZMod.val_natCast_of_lt hn_lt

private lemma cubeSites_card_le {d L ℓ : ℕ} [NeZero L] (hℓ : 1 ≤ ℓ)
    (c : Fin d → ZMod (L / ℓ)) :
    (cubeSites L ℓ c).card ≤ ℓ ^ d := by
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le Nat.zero_lt_one hℓ
  let proj (u : Torus d L) : Fin d → Fin ℓ := fun j => ⟨(u j).val % ℓ, Nat.mod_lt _ hℓ_pos⟩
  have hinj : Set.InjOn proj (cubeSites L ℓ c : Set (Torus d L)) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have hu₁' : ∀ j : Fin d, (u₁ j).val / ℓ = (c j).val :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).2
    have hu₂' : ∀ j : Fin d, (u₂ j).val / ℓ = (c j).val :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hu₂)).2
    funext j
    apply ZMod.val_injective L
    have hmod : (u₁ j).val % ℓ = (u₂ j).val % ℓ := congrArg Fin.val (congrFun hEq j)
    have hdiv : (u₁ j).val / ℓ = (u₂ j).val / ℓ := (hu₁' j).trans (hu₂' j).symm
    calc
      (u₁ j).val = ℓ * ((u₁ j).val / ℓ) + (u₁ j).val % ℓ := (Nat.div_add_mod (u₁ j).val ℓ).symm
      _ = ℓ * ((u₂ j).val / ℓ) + (u₂ j).val % ℓ := by rw [hdiv, hmod]
      _ = (u₂ j).val := Nat.div_add_mod (u₂ j).val ℓ
  calc
    (cubeSites L ℓ c).card = ((cubeSites L ℓ c).image proj).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin d → Fin ℓ)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = ℓ ^ d := by simp

private lemma card_blockNeighborhood_containing_cube_le {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hs : 1 ≤ s) (hk : 2 ≤ k) (hdiv : levelSide s k ∣ L)
    (q : Torus d (L / levelSide s 1)) :
    have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
    let jTop : Fin k := ⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩
    letI : NeZero (L / levelSide s (jTop.val + 1)) := hgrid jTop
    ((Finset.univ.filter fun c : Torus d (L / levelSide s (jTop.val + 1)) =>
        cubeSites L (levelSide s 1) q ⊆
          blockNeighborhood (⟨jTop, c⟩ : GridBlock d s k L)).card) ≤ 3 ^ d := by
  have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
  let jTop : Fin k := ⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩
  letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
  letI : NeZero (L / levelSide s (jTop.val + 1)) := hgrid jTop
  let ℓ' : ℕ := levelSide s (jTop.val + 1)
  have hℓ'_eq : ℓ' = levelSide s k :=
    congrArg (levelSide s) (Nat.sub_add_cancel hk0)
  have hdiv' : ℓ' ∣ L := hℓ'_eq.symm ▸ hdiv
  have hs_pos : 0 < levelSide s 1 := lt_of_lt_of_le Nat.zero_lt_one hs
  have hs_dvd_L : levelSide s 1 ∣ L :=
    dvd_trans (levelSide_dvd s (Nat.succ_le_of_lt hk0)) hdiv
  let m : ℕ := L / ℓ'
  let xq : Torus d L := fun i => (((q i).val * levelSide s 1 : ℕ) : ZMod L)
  have hxq_val : ∀ i : Fin d, (xq i).val = (q i).val * levelSide s 1 := by
    intro i
    apply ZMod.val_natCast_of_lt
    calc
      (q i).val * levelSide s 1 < (L / levelSide s 1) * levelSide s 1 :=
        Nat.mul_lt_mul_of_pos_right (ZMod.val_lt (q i)) hs_pos
      _ = L := Nat.div_mul_cancel hs_dvd_L
  have hxq_mem : xq ∈ cubeSites L (levelSide s 1) q := by
    rw [cubeSites, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i => ?_⟩
    rw [hxq_val i, Nat.mul_div_cancel _ hs_pos]
  let cq : Torus d m := fun i => (((xq i).val / ℓ' : ℕ) : ZMod m)
  have hcq_val : ∀ i : Fin d, (cq i).val = (xq i).val / ℓ' := by
    intro i
    apply ZMod.val_natCast_of_lt
    have hlt : (xq i).val < ℓ' * m := by
      dsimp only [m]
      rw [Nat.mul_div_cancel' hdiv']
      exact ZMod.val_lt (xq i)
    exact Nat.div_lt_of_lt_mul hlt
  let stepFn (v : ZMod m) (t : Fin 3) : ZMod m :=
    if t.val = 0 then v else if t.val = 1 then v + 1 else v - 1
  let nbrImg : Finset (Torus d m) :=
    (Finset.univ : Finset (Fin d → Fin 3)).image fun δ i => stepFn (cq i) (δ i)
  have hsub :
      (Finset.univ.filter fun c : Torus d m =>
        cubeSites L (levelSide s 1) q ⊆ blockNeighborhood (⟨jTop, c⟩ : GridBlock d s k L)) ⊆
      nbrImg := by
    intro c hc
    have hxq_nb : xq ∈ blockNeighborhood (⟨jTop, c⟩ : GridBlock d s k L) :=
      (Finset.mem_filter.mp hc).2 hxq_mem
    dsimp only [blockNeighborhood, blockSites] at hxq_nb
    rw [Finset.mem_biUnion] at hxq_nb
    rcases hxq_nb with ⟨c', hc'_nbr, hxq_c'⟩
    have hc'_eq : c' = cq := by
      funext i
      apply ZMod.val_injective m
      have h1 : (xq i).val / ℓ' = (c' i).val := (Finset.mem_filter.mp hxq_c').2 i
      rw [hcq_val i, h1]
    have hrel : cq = c ∨ gridNeighbor c cq := by
      rw [hc'_eq] at hc'_nbr
      exact (Finset.mem_filter.mp hc'_nbr).2
    have hcoord : ∀ i : Fin d, c i = cq i ∨ c i = cq i + 1 ∨ c i = cq i - 1 := by
      intro i
      rcases hrel with hEq | ⟨_, hj⟩
      · exact Or.inl (congrFun hEq.symm i)
      · rcases hj i with h0 | h1 | h2
        · exact Or.inl h0.symm
        · refine Or.inr (Or.inr ?_)
          calc
            c i = (c i + 1) - 1 := by abel
            _ = cq i - 1 := by rw [← h1]
        · exact Or.inr (Or.inl h2)
    let δ : Fin d → Fin 3 := fun i =>
      if c i = cq i then ⟨0, by decide⟩
      else if c i = cq i + 1 then ⟨1, by decide⟩
      else ⟨2, by decide⟩
    refine Finset.mem_image.mpr ⟨δ, Finset.mem_univ δ, ?_⟩
    funext i
    by_cases h0 : c i = cq i
    · have hδ0 : δ i = ⟨0, by decide⟩ := by dsimp only [δ]; rw [if_pos h0]
      have hδ : (δ i).val = 0 := congrArg Fin.val hδ0
      dsimp only [stepFn]
      rw [if_pos hδ]
      exact h0.symm
    · by_cases h1 : c i = cq i + 1
      · have hδ1 : δ i = ⟨1, by decide⟩ := by dsimp only [δ]; rw [if_neg h0, if_pos h1]
        have hδ : (δ i).val = 1 := congrArg Fin.val hδ1
        dsimp only [stepFn]
        rw [if_neg (by omega : (δ i).val ≠ 0), if_pos hδ]
        exact h1.symm
      · have hδ2 : δ i = ⟨2, by decide⟩ := by dsimp only [δ]; rw [if_neg h0, if_neg h1]
        have hδ : (δ i).val = 2 := congrArg Fin.val hδ2
        have h2 : c i = cq i - 1 := by
          rcases hcoord i with h0' | h1' | h2'
          · exact False.elim (h0 h0')
          · exact False.elim (h1 h1')
          · exact h2'
        dsimp only [stepFn]
        rw [if_neg (by omega : (δ i).val ≠ 0), if_neg (by omega : (δ i).val ≠ 1)]
        exact h2.symm
  calc
    ((Finset.univ.filter fun c : Torus d m =>
        cubeSites L (levelSide s 1) q ⊆ blockNeighborhood (⟨jTop, c⟩ : GridBlock d s k L)).card)
      ≤ nbrImg.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin d → Fin 3)).card := Finset.card_image_le
    _ = 3 ^ d := by simp

private lemma sum_card_filter_le {α β : Type*} (S : Finset α) (T : Finset β)
    (R : α → β → Prop) [∀ a b, Decidable (R a b)]
    (K : ℕ) (hK : ∀ b ∈ T, (S.filter (fun a => R a b)).card ≤ K) :
    ∑ a ∈ S, (T.filter (fun b => R a b)).card ≤ K * T.card := by
  have h1 :
      (∑ a ∈ S, (T.filter (fun b => R a b)).card) =
        ∑ a ∈ S, ∑ b ∈ T, if R a b then 1 else 0 :=
    Finset.sum_congr rfl fun a _ => Finset.card_filter (fun b => R a b) T
  rw [h1, Finset.sum_comm]
  calc
    ∑ b ∈ T, ∑ a ∈ S, (if R a b then 1 else 0)
      = ∑ b ∈ T, (S.filter (fun a => R a b)).card :=
        Finset.sum_congr rfl fun b _ => (Finset.card_filter (fun a => R a b) S).symm
    _ ≤ ∑ _b ∈ T, K := Finset.sum_le_sum hK
    _ = K * T.card := by rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]

private lemma sum_payCountIn_blockNeighborhood_le {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hs : 1 ≤ s) (hk : 2 ≤ k) (hdiv : levelSide s k ∣ L)
    (lam : Leaf d s k L) :
    have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
    let jTop : Fin k := ⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩
    (∑ c : Torus d (L / levelSide s (jTop.val + 1)),
      (payCountIn hk0 lam (blockNeighborhood ⟨jTop, c⟩) : ℝ)) ≤
      ((3 ^ d : ℕ) : ℝ) * (payCount hk0 lam : ℝ) := by
  have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
  let jTop : Fin k := ⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩
  letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
  letI : NeZero (L / levelSide s (jTop.val + 1)) := hgrid jTop
  let m : ℕ := L / levelSide s (jTop.val + 1)
  let kind := leafCubeKind hk0 lam
  let T₁ := Finset.univ.filter fun q : Torus d (L / levelSide s 1) => kind q = .n
  let T₂ := (Finset.univ.product Finset.univ).filter
    fun p : Torus d (L / levelSide s 1) × Torus d (L / levelSide s 1) =>
      gridNeighbor p.1 p.2 ∧ kind p.1 = .e ∧ kind p.2 = .h
  let inNb (c : Torus d m) (q : Torus d (L / levelSide s 1)) : Prop :=
    cubeSites L (levelSide s 1) q ⊆ blockNeighborhood (⟨jTop, c⟩ : GridBlock d s k L)
  letI : ∀ c q, Decidable (inNb c q) := fun _ _ => inferInstance
  have hcard_q :
      ∀ q : Torus d (L / levelSide s 1),
        (Finset.univ.filter (fun c : Torus d m => inNb c q)).card ≤ 3 ^ d :=
    fun q => card_blockNeighborhood_containing_cube_le hs hk hdiv q
  have hnat :
      (∑ c : Torus d m, payCountIn hk0 lam (blockNeighborhood (⟨jTop, c⟩ : GridBlock d s k L))) ≤
        3 ^ d * payCount hk0 lam := by
    have hrewrite :
        ∀ c : Torus d m,
          payCountIn hk0 lam (blockNeighborhood (⟨jTop, c⟩ : GridBlock d s k L)) =
            (T₁.filter (fun q => inNb c q)).card +
              (T₂.filter (fun p => inNb c p.1 ∧ inNb c p.2)).card := by
      intro c
      dsimp only [payCountIn, T₁, T₂, kind, inNb]
      congr 1
      · congr 1; ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩
      · congr 1; ext p
        simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
          Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, h1, h2⟩, fun ⟨h3, h1, h2⟩ => ⟨h1, h2, h3⟩⟩
    have hsum_eq :
        (∑ c : Torus d m, payCountIn hk0 lam (blockNeighborhood (⟨jTop, c⟩ : GridBlock d s k L))) =
          (∑ c : Torus d m, (T₁.filter (fun q => inNb c q)).card) +
            (∑ c : Torus d m, (T₂.filter (fun p => inNb c p.1 ∧ inNb c p.2)).card) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => hrewrite c
    have hsum1 : ∑ c : Torus d m, (T₁.filter (fun q => inNb c q)).card ≤ 3 ^ d * T₁.card :=
      sum_card_filter_le Finset.univ T₁ inNb (3 ^ d) (fun q _ => hcard_q q)
    have hsum2 :
        ∑ c : Torus d m, (T₂.filter (fun p => inNb c p.1 ∧ inNb c p.2)).card ≤
          3 ^ d * T₂.card := by
      refine sum_card_filter_le Finset.univ T₂ (fun c p => inNb c p.1 ∧ inNb c p.2) (3 ^ d) ?_
      intro p _
      refine le_trans (Finset.card_le_card ?_) (hcard_q p.1)
      intro c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, (Finset.mem_filter.mp hc).2.1⟩
    rw [hsum_eq]
    calc
      (∑ c : Torus d m, (T₁.filter (fun q => inNb c q)).card) +
          ∑ c : Torus d m, (T₂.filter (fun p => inNb c p.1 ∧ inNb c p.2)).card
        ≤ 3 ^ d * T₁.card + 3 ^ d * T₂.card := Nat.add_le_add hsum1 hsum2
      _ = 3 ^ d * payCount hk0 lam := by
          dsimp only [payCount, T₁, T₂, kind]
          rw [Nat.mul_add]
  exact_mod_cast hnat

private def embCoreSite {d : ℕ} (ℓ' R m L : ℕ)
    (c : Torus d m) (v : Fin d → Fin (ℓ' - 2 * R)) : Torus d L :=
  fun j => (((c j).val * ℓ' + R + (v j).val : ℕ) : ZMod L)

private lemma embCoreSite_props {d ℓ' L : ℕ} [NeZero L]
    (hdiv' : ℓ' ∣ L) [NeZero (L / ℓ')]
    (x y : Lattice d) (h2R' : 2 * l1Dist y x < ℓ') :
    let R : ℕ := l1Dist y x
    let r : Lattice d := y - x
    let m : ℕ := L / ℓ'
    (∀ (c : Torus d m) (v : Fin d → Fin (ℓ' - 2 * R)) (j : Fin d),
      (embCoreSite ℓ' R m L c v j).val = (c j).val * ℓ' + R + (v j).val) ∧
    (∀ (c : Torus d m) (v : Fin d → Fin (ℓ' - 2 * R)),
      embCoreSite ℓ' R m L c v ∈ cubeSites L ℓ' c) ∧
    (∀ (c : Torus d m) (v : Fin d → Fin (ℓ' - 2 * R)) (j : Fin d),
      0 ≤ ((embCoreSite ℓ' R m L c v j).val : ℤ) + r j ∧
      ((embCoreSite ℓ' R m L c v j).val : ℤ) + r j < (L : ℤ)) ∧
    (∀ (c : Torus d m) (v : Fin d → Fin (ℓ' - 2 * R)),
      embCoreSite ℓ' R m L c v + toTorus L r ∈ cubeSites L ℓ' c) ∧
    Function.Injective
      (fun p : Torus d m × (Fin d → Fin (ℓ' - 2 * R)) => embCoreSite ℓ' R m L p.1 p.2) := by
  have hℓ'_pos : 0 < ℓ' := by omega
  let R : ℕ := l1Dist y x
  have h2R_lt : 2 * R < ℓ' := h2R'
  let r : Lattice d := y - x
  let m : ℕ := L / ℓ'
  have hmℓ : m * ℓ' = L := Nat.div_mul_cancel hdiv'
  have hemb_val :
      ∀ (c : Torus d m) (v : Fin d → Fin (ℓ' - 2 * R)) (j : Fin d),
        (embCoreSite ℓ' R m L c v j).val = (c j).val * ℓ' + R + (v j).val := by
    intro c v j
    dsimp only [embCoreSite]
    apply ZMod.val_natCast_of_lt
    have hc_lt : (c j).val + 1 ≤ m := Nat.succ_le_of_lt (ZMod.val_lt (c j))
    have hv_lt : (v j).val < ℓ' - 2 * R := (v j).isLt
    calc
      (c j).val * ℓ' + R + (v j).val
        < ((c j).val + 1) * ℓ' := by rw [Nat.add_one_mul (c j).val ℓ']; omega
      _ ≤ m * ℓ' := Nat.mul_le_mul_right ℓ' hc_lt
      _ = L := hmℓ
  have hemb_in_cube :
      ∀ (c : Torus d m) (v : Fin d → Fin (ℓ' - 2 * R)),
        embCoreSite ℓ' R m L c v ∈ cubeSites L ℓ' c := by
    intro c v
    rw [cubeSites, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j => ?_⟩
    rw [hemb_val c v j]
    have hlt : R + (v j).val < ℓ' := by have := (v j).isLt; omega
    rw [Nat.add_assoc, Nat.add_comm ((c j).val * ℓ'), Nat.add_mul_div_right _ _ hℓ'_pos,
      Nat.div_eq_of_lt hlt, zero_add]
  have hr_bound : ∀ j : Fin d, -(R : ℤ) ≤ r j ∧ r j ≤ (R : ℤ) := by
    intro j
    have hle : (r j).natAbs ≤ R :=
      Finset.single_le_sum (f := fun i : Fin d => (y i - x i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hemb_int :
      ∀ (c : Torus d m) (v : Fin d → Fin (ℓ' - 2 * R)) (j : Fin d),
        0 ≤ ((embCoreSite ℓ' R m L c v j).val : ℤ) + r j ∧
        ((embCoreSite ℓ' R m L c v j).val : ℤ) + r j < (L : ℤ) := by
    intro c v j
    rw [hemb_val c v j]
    have hc_lt : (c j).val + 1 ≤ m := Nat.succ_le_of_lt (ZMod.val_lt (c j))
    have hmul : (c j).val * ℓ' + ℓ' ≤ L := by
      rw [← Nat.add_one_mul (c j).val ℓ']
      exact hmℓ ▸ Nat.mul_le_mul_right ℓ' hc_lt
    have hv_lt : (v j).val < ℓ' - 2 * R := (v j).isLt
    have hrj := hr_bound j
    omega
  have hemb_shift_in_cube :
      ∀ (c : Torus d m) (v : Fin d → Fin (ℓ' - 2 * R)),
        embCoreSite ℓ' R m L c v + toTorus L r ∈ cubeSites L ℓ' c := by
    intro c v
    rw [cubeSites, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j => ?_⟩
    obtain ⟨h0, hL_lt⟩ := hemb_int c v j
    have hval := zmod_val_add_int (embCoreSite ℓ' R m L c v j) (r j) h0 hL_lt
    change (embCoreSite ℓ' R m L c v j + (r j : ZMod L)).val / ℓ' = (c j).val
    rw [hval, hemb_val c v j]
    have hv_lt : (v j).val < ℓ' - 2 * R := (v j).isLt
    have hrj := hr_bound j
    let rem' : ℕ := ((R : ℤ) + ((v j).val : ℤ) + r j).toNat
    have hrem_lt : rem' < ℓ' := by omega
    have htot : ((((c j).val * ℓ' + R + (v j).val : ℕ) : ℤ) + r j).toNat =
        (c j).val * ℓ' + rem' := by omega
    rw [htot, Nat.add_comm ((c j).val * ℓ') rem', Nat.add_mul_div_right _ _ hℓ'_pos,
      Nat.div_eq_of_lt hrem_lt, zero_add]
  have hemb_inj :
      Function.Injective
        (fun p : Torus d m × (Fin d → Fin (ℓ' - 2 * R)) => embCoreSite ℓ' R m L p.1 p.2) := by
    intro p₁ p₂ hEq
    have hEq' : embCoreSite ℓ' R m L p₁.1 p₁.2 = embCoreSite ℓ' R m L p₂.1 p₂.2 := hEq
    have hc_eq : p₁.1 = p₂.1 := by
      funext j
      apply ZMod.val_injective m
      have h1 : (embCoreSite ℓ' R m L p₁.1 p₁.2 j).val / ℓ' = (p₁.1 j).val :=
        (Finset.mem_filter.mp (hemb_in_cube p₁.1 p₁.2)).2 j
      have h2 : (embCoreSite ℓ' R m L p₂.1 p₂.2 j).val / ℓ' = (p₂.1 j).val :=
        (Finset.mem_filter.mp (hemb_in_cube p₂.1 p₂.2)).2 j
      rw [← h1, ← h2, hEq']
    have hv_eq : p₁.2 = p₂.2 := by
      funext j
      apply Fin.ext
      have hval_eq : (embCoreSite ℓ' R m L p₁.1 p₁.2 j).val =
          (embCoreSite ℓ' R m L p₂.1 p₂.2 j).val :=
        congrArg ZMod.val (congrFun hEq' j)
      rw [hemb_val, hemb_val, hc_eq] at hval_eq
      omega
    exact Prod.ext hc_eq hv_eq
  exact ⟨hemb_val, hemb_in_cube, hemb_int, hemb_shift_in_cube, hemb_inj⟩

private lemma coreSites_disagree_card_le {d s k L M : ℕ}
    (hd : 2 ≤ d) (hk : 2 ≤ k) [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hM : 20 ≤ M) (hs : M + 2 ≤ s)
    (hdiv : levelSide s k ∣ L) (hL_3ell : 3 * levelSide s k ≤ L)
    (b : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1 / 16)
    (x y : Lattice d) (h2R : 2 * l1Dist y x < levelSide s k)
    (W : Finset (Torus d L)) :
    have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
    let R : ℕ := l1Dist y x
    let jTop : Fin k := ⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩
    let ℓ' : ℕ := levelSide s (jTop.val + 1)
    let m : ℕ := L / ℓ'
    letI : NeZero m := hgrid jTop
    let tr : Torus d L := toTorus L (y - x)
    let allCores : Finset (Torus d L) :=
      (Finset.univ : Finset (Torus d m × (Fin d → Fin (ℓ' - 2 * R)))).image
        (fun p => embCoreSite ℓ' R m L p.1 p.2)
    ((allCores.filter (fun u => u ∈ W ↔ (u + tr) ∉ W)).card : ℝ) ≤
      4 * b * ((L ^ d : ℕ) : ℝ) +
        ((3 ^ d : ℕ) : ℝ) * ((ℓ' ^ d : ℕ) : ℝ) *
          (payCount hk0 (leafOf (s := s) hk0 M b W) : ℝ) := by
  have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
  have hs1 : 1 ≤ s := by omega
  let R : ℕ := l1Dist y x
  let jTop : Fin k := ⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩
  let ℓ' : ℕ := levelSide s (jTop.val + 1)
  have hℓ'_eq : ℓ' = levelSide s k :=
    congrArg (levelSide s) (Nat.sub_add_cancel hk0)
  have hdiv' : ℓ' ∣ L := hℓ'_eq.symm ▸ hdiv
  have h2R' : 2 * l1Dist y x < ℓ' := hℓ'_eq.symm ▸ h2R
  letI : NeZero (L / ℓ') := hgrid jTop
  let m : ℕ := L / ℓ'
  letI : NeZero m := hgrid jTop
  have hmℓ : m * ℓ' = L := Nat.div_mul_cancel hdiv'
  obtain ⟨_, hemb_in_cube, _, hemb_shift_in_cube, _⟩ :=
    embCoreSite_props (L := L) hdiv' x y h2R'
  let tr : Torus d L := toTorus L (y - x)
  let allCores : Finset (Torus d L) :=
    (Finset.univ : Finset (Torus d m × (Fin d → Fin (ℓ' - 2 * R)))).image
      (fun p => embCoreSite ℓ' R m L p.1 p.2)
  let coreOf (c : Torus d m) : Finset (Torus d L) :=
    (Finset.univ : Finset (Fin d → Fin (ℓ' - 2 * R))).image (embCoreSite ℓ' R m L c)
  have hallCores_sub : allCores ⊆ Finset.univ.biUnion coreOf := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨⟨c, v⟩, _, rfl⟩
    exact Finset.mem_biUnion.mpr
      ⟨c, Finset.mem_univ c, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
  obtain ⟨_c51, _C51, _hc51, _hC51, h51⟩ := lemma_5_1 d hd
  let lam : Leaf d s k L := leafOf (s := s) hk0 M b W
  obtain ⟨_, hdeep_inv, htop_inv⟩ :=
    leaf_termination_invariants (d := d) (s := s) (k := k) (L := L)
      hd hk M hM hs hdiv hL_3ell b hb0 hb1 W
  obtain ⟨_, _, h51_child, _⟩ := h51 b hb0 hb1 M s k L hk hM hs hdiv hL_3ell W
  let isDeepC (c : Torus d m) : Prop :=
    isDeepBlock lam.read (fun B' => (lam.label B').getD .n) (⟨jTop, c⟩ : GridBlock d s k L)
  letI := Classical.decPred isDeepC
  have hcard_split :
      (allCores.filter (fun u => u ∈ W ↔ (u + tr) ∉ W)).card ≤
        ∑ c : Torus d m, ((coreOf c).filter (fun u => u ∈ W ↔ (u + tr) ∉ W)).card := by
    calc
      (allCores.filter (fun u => u ∈ W ↔ (u + tr) ∉ W)).card
        ≤ ((Finset.univ.biUnion coreOf).filter (fun u => u ∈ W ↔ (u + tr) ∉ W)).card :=
          Finset.card_le_card
            (Finset.filter_subset_filter (fun u => u ∈ W ↔ (u + tr) ∉ W) hallCores_sub)
      _ = (Finset.univ.biUnion (fun c =>
            (coreOf c).filter (fun u => u ∈ W ↔ (u + tr) ∉ W))).card := by
          rw [Finset.filter_biUnion Finset.univ coreOf (fun u => u ∈ W ↔ (u + tr) ∉ W)]
      _ ≤ ∑ c : Torus d m, ((coreOf c).filter (fun u => u ∈ W ↔ (u + tr) ∉ W)).card :=
          Finset.card_biUnion_le
  have hper_c :
      ∀ c : Torus d m,
        (((coreOf c).filter (fun u => u ∈ W ↔ (u + tr) ∉ W)).card : ℝ) ≤
          4 * b * ((ℓ' ^ d : ℕ) : ℝ) +
            (if ¬ isDeepC c then ((ℓ' ^ d : ℕ) : ℝ) else 0) := by
    intro c
    by_cases hdeep : isDeepC c
    · simp only [hdeep, not_true_eq_false, ↓reduceIte, add_zero]
      have hBcard :
          ((blockSites (⟨jTop, c⟩ : GridBlock d s k L)).card : ℝ) ≤ ((ℓ' ^ d : ℕ) : ℝ) :=
        Nat.cast_le.mpr (cubeSites_card_le (d := d) (L := L) (ℓ := ℓ') (by omega) c)
      rcases hdeep_inv ⟨jTop, c⟩ hdeep with ⟨_, he_le⟩ | ⟨_, hh_le⟩
      · let A := W ∩ blockSites (⟨jTop, c⟩ : GridBlock d s k L)
        have hsub :
            (coreOf c).filter (fun u => u ∈ W ↔ (u + tr) ∉ W) ⊆
              A ∪ A.image (· - tr) := by
          intro u hu
          obtain ⟨hu_core, hu_dis⟩ := Finset.mem_filter.mp hu
          rcases Finset.mem_image.mp hu_core with ⟨v, _, rfl⟩
          have hin1 : embCoreSite ℓ' R m L c v ∈ blockSites (⟨jTop, c⟩ : GridBlock d s k L) :=
            hemb_in_cube c v
          have hin2 :
              embCoreSite ℓ' R m L c v + tr ∈ blockSites (⟨jTop, c⟩ : GridBlock d s k L) :=
            hemb_shift_in_cube c v
          by_cases hw : embCoreSite ℓ' R m L c v ∈ W
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hin1⟩)
          · have hw2 : embCoreSite ℓ' R m L c v + tr ∈ W := by
              by_contra hnot
              exact hw (hu_dis.mpr hnot)
            refine Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨embCoreSite ℓ' R m L c v + tr,
                Finset.mem_inter.mpr ⟨hw2, hin2⟩, by abel⟩)
        have hcard2 :
            ((coreOf c).filter (fun u => u ∈ W ↔ (u + tr) ∉ W)).card ≤ 2 * A.card := by
          calc
            ((coreOf c).filter (fun u => u ∈ W ↔ (u + tr) ∉ W)).card
              ≤ (A ∪ A.image (· - tr)).card := Finset.card_le_card hsub
            _ ≤ A.card + (A.image (· - tr)).card := Finset.card_union_le _ _
            _ ≤ A.card + A.card := Nat.add_le_add_left Finset.card_image_le _
            _ = 2 * A.card := (Nat.two_mul _).symm
        have hcard2_real :
            (((coreOf c).filter (fun u => u ∈ W ↔ (u + tr) ∉ W)).card : ℝ) ≤
              2 * (A.card : ℝ) := by exact_mod_cast hcard2
        dsimp only [A] at hcard2_real
        calc
          (((coreOf c).filter (fun u => u ∈ W ↔ (u + tr) ∉ W)).card : ℝ)
            ≤ 2 * ((W ∩ blockSites (⟨jTop, c⟩ : GridBlock d s k L)).card : ℝ) := hcard2_real
          _ ≤ 2 * (2 * b * ((blockSites (⟨jTop, c⟩ : GridBlock d s k L)).card : ℝ)) :=
              mul_le_mul_of_nonneg_left he_le (by norm_num)
          _ ≤ 2 * (2 * b * ((ℓ' ^ d : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hBcard (by positivity)) (by norm_num)
          _ = 4 * b * ((ℓ' ^ d : ℕ) : ℝ) := by ring
      · let A := blockSites (⟨jTop, c⟩ : GridBlock d s k L) \ W
        have hsub :
            (coreOf c).filter (fun u => u ∈ W ↔ (u + tr) ∉ W) ⊆
              A ∪ A.image (· - tr) := by
          intro u hu
          obtain ⟨hu_core, hu_dis⟩ := Finset.mem_filter.mp hu
          rcases Finset.mem_image.mp hu_core with ⟨v, _, rfl⟩
          have hin1 : embCoreSite ℓ' R m L c v ∈ blockSites (⟨jTop, c⟩ : GridBlock d s k L) :=
            hemb_in_cube c v
          have hin2 :
              embCoreSite ℓ' R m L c v + tr ∈ blockSites (⟨jTop, c⟩ : GridBlock d s k L) :=
            hemb_shift_in_cube c v
          by_cases hw : embCoreSite ℓ' R m L c v ∈ W
          · have hw2 : (embCoreSite ℓ' R m L c v + tr) ∉ W := hu_dis.mp hw
            refine Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨embCoreSite ℓ' R m L c v + tr,
                Finset.mem_sdiff.mpr ⟨hin2, hw2⟩, by abel⟩)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hin1, hw⟩)
        have hcard2 :
            ((coreOf c).filter (fun u => u ∈ W ↔ (u + tr) ∉ W)).card ≤ 2 * A.card := by
          calc
            ((coreOf c).filter (fun u => u ∈ W ↔ (u + tr) ∉ W)).card
              ≤ (A ∪ A.image (· - tr)).card := Finset.card_le_card hsub
            _ ≤ A.card + (A.image (· - tr)).card := Finset.card_union_le _ _
            _ ≤ A.card + A.card := Nat.add_le_add_left Finset.card_image_le _
            _ = 2 * A.card := (Nat.two_mul _).symm
        have hcard2_real :
            (((coreOf c).filter (fun u => u ∈ W ↔ (u + tr) ∉ W)).card : ℝ) ≤
              2 * (A.card : ℝ) := by exact_mod_cast hcard2
        dsimp only [A] at hcard2_real
        calc
          (((coreOf c).filter (fun u => u ∈ W ↔ (u + tr) ∉ W)).card : ℝ)
            ≤ 2 * ((blockSites (⟨jTop, c⟩ : GridBlock d s k L) \ W).card : ℝ) := hcard2_real
          _ ≤ 2 * (2 * b * ((blockSites (⟨jTop, c⟩ : GridBlock d s k L)).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hh_le (by norm_num)
          _ ≤ 2 * (2 * b * ((ℓ' ^ d : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hBcard (by positivity)) (by norm_num)
          _ = 4 * b * ((ℓ' ^ d : ℕ) : ℝ) := by ring
    · simp only [hdeep, not_false_eq_true, ↓reduceIte]
      have hcore_le : (coreOf c).card ≤ ℓ' ^ d := by
        calc
          (coreOf c).card ≤ (Finset.univ : Finset (Fin d → Fin (ℓ' - 2 * R))).card :=
            Finset.card_image_le
          _ = (ℓ' - 2 * R) ^ d := by simp
          _ ≤ ℓ' ^ d := Nat.pow_le_pow_left (Nat.sub_le _ _) d
      have hfilt_le :
          (((coreOf c).filter (fun u => u ∈ W ↔ (u + tr) ∉ W)).card : ℝ) ≤ ((ℓ' ^ d : ℕ) : ℝ) := by
        exact_mod_cast le_trans
          (Finset.card_filter_le (coreOf c) (fun u => u ∈ W ↔ (u + tr) ∉ W)) hcore_le
      have h4b_nonneg : 0 ≤ 4 * b * ((ℓ' ^ d : ℕ) : ℝ) := by positivity
      linarith
  have hnondeep_pay :
      (∑ c : Torus d m, if ¬ isDeepC c then ((ℓ' ^ d : ℕ) : ℝ) else 0) ≤
        ((3 ^ d : ℕ) : ℝ) * ((ℓ' ^ d : ℕ) : ℝ) * (payCount hk0 lam : ℝ) := by
    have h1 :
        ∀ c : Torus d m,
          (if ¬ isDeepC c then (1 : ℝ) else 0) ≤
            (payCountIn hk0 lam (blockNeighborhood (⟨jTop, c⟩ : GridBlock d s k L)) : ℝ) := by
      intro c
      by_cases hdeep : isDeepC c
      · simp only [hdeep, not_true_eq_false, ↓reduceIte]
        exact Nat.cast_nonneg _
      · simp only [hdeep, not_false_eq_true, ↓reduceIte]
        have hchildren := (htop_inv c).2 hdeep
        have hjpos : 0 < (⟨jTop, c⟩ : GridBlock d s k L).1.val := by
          dsimp only [jTop]; omega
        have hge1 := h51_child ⟨jTop, c⟩ hjpos hchildren
        exact_mod_cast hge1
    have h2 := sum_payCountIn_blockNeighborhood_le hs1 hk hdiv lam
    calc
      (∑ c : Torus d m, if ¬ isDeepC c then ((ℓ' ^ d : ℕ) : ℝ) else 0)
        = ((ℓ' ^ d : ℕ) : ℝ) * ∑ c : Torus d m, (if ¬ isDeepC c then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            split_ifs <;> ring
      _ ≤ ((ℓ' ^ d : ℕ) : ℝ) *
            ∑ c : Torus d m,
              (payCountIn hk0 lam (blockNeighborhood (⟨jTop, c⟩ : GridBlock d s k L)) : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => h1 c) (Nat.cast_nonneg _)
      _ ≤ ((ℓ' ^ d : ℕ) : ℝ) * (((3 ^ d : ℕ) : ℝ) * (payCount hk0 lam : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = ((3 ^ d : ℕ) : ℝ) * ((ℓ' ^ d : ℕ) : ℝ) * (payCount hk0 lam : ℝ) := by ring
  have h4b_sum :
      (∑ _c : Torus d m, 4 * b * ((ℓ' ^ d : ℕ) : ℝ)) = 4 * b * ((L ^ d : ℕ) : ℝ) := by
    have hm_card : (Finset.univ : Finset (Torus d m)).card = m ^ d := by simp [Torus]
    have hmul_pow : m ^ d * ℓ' ^ d = L ^ d := by rw [← Nat.mul_pow, hmℓ]
    rw [Finset.sum_const, hm_card, nsmul_eq_mul]
    calc
      ((m ^ d : ℕ) : ℝ) * (4 * b * ((ℓ' ^ d : ℕ) : ℝ))
        = 4 * b * (((m ^ d * ℓ' ^ d : ℕ) : ℝ)) := by push_cast; ring
      _ = 4 * b * ((L ^ d : ℕ) : ℝ) := by rw [hmul_pow]
  have hcard_split_real :
      ((allCores.filter (fun u => u ∈ W ↔ (u + tr) ∉ W)).card : ℝ) ≤
        ∑ c : Torus d m, (((coreOf c).filter (fun u => u ∈ W ↔ (u + tr) ∉ W)).card : ℝ) := by
    exact_mod_cast hcard_split
  have hsum_per_c := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hper_c c
  rw [Finset.sum_add_distrib, h4b_sum] at hsum_per_c
  dsimp only [lam] at hnondeep_pay
  linarith [hcard_split_real, hsum_per_c, hnondeep_pay]

private lemma coreSites_step4_bound {d s k L M : ℕ} {U : Repulsion} {T : ℝ} (hT : 0 < T)
    (hd : 2 ≤ d) (hk : 2 ≤ k) [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hL3 : 3 ≤ L) (hM : 20 ≤ M) (hs : M + 2 ≤ s)
    (hdiv : levelSide s k ∣ L) (hL_3ell : 3 * levelSide s k ≤ L)
    (b : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1 / 16)
    (sys : InfiniteSystemInput d U T hT) (ω : sys.InfState) (x y : Lattice d)
    (h2R : 2 * l1Dist y x < levelSide s k) :
    have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
    let R : ℕ := l1Dist y x
    let f : State d L U := sys.restrictToTorus ω L hL3
    ((((levelSide s k - 2 * R : ℕ) : ℝ) / ((levelSide s k : ℕ) : ℝ)) ^ d) *
        disagreeProb sys ω x y ≤
      4 * b +
        ((3 ^ d : ℕ) : ℝ) * (((levelSide s k ^ d : ℕ) : ℝ) / ((L ^ d : ℕ) : ℝ)) *
          ∑ W : Finset (Torus d L),
            f.heavyLaw W * (payCount hk0 (leafOf (s := s) hk0 M b W) : ℝ) := by
  have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
  let r : Lattice d := y - x
  let R : ℕ := l1Dist y x
  let jTop : Fin k := ⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩
  let ℓ' : ℕ := levelSide s (jTop.val + 1)
  have hℓ'_eq : ℓ' = levelSide s k :=
    congrArg (levelSide s) (Nat.sub_add_cancel hk0)
  have hdiv' : ℓ' ∣ L := hℓ'_eq.symm ▸ hdiv
  have h2R' : 2 * l1Dist y x < ℓ' := hℓ'_eq.symm ▸ h2R
  letI : NeZero (L / ℓ') := hgrid jTop
  let m : ℕ := L / ℓ'
  letI : NeZero m := hgrid jTop
  have hmℓ : m * ℓ' = L := Nat.div_mul_cancel hdiv'
  obtain ⟨_, _, hemb_int, _, hemb_inj⟩ :=
    embCoreSite_props (L := L) hdiv' x y h2R'
  let allCores : Finset (Torus d L) :=
    (Finset.univ : Finset (Torus d m × (Fin d → Fin (ℓ' - 2 * R)))).image
      (fun p => embCoreSite ℓ' R m L p.1 p.2)
  have hallCores_card : allCores.card = m ^ d * (ℓ' - 2 * R) ^ d := by
    dsimp only [allCores]
    rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ]
    simp [Torus, m, R]
  let f : State d L U := sys.restrictToTorus ω L hL3
  let tr : Torus d L := toTorus L r
  have hdisagree_site :
      ∀ u ∈ allCores,
        (∑ W : Finset (Torus d L), if (u ∈ W ↔ (u + tr) ∉ W) then f.heavyLaw W else 0) =
          disagreeProb sys ω x y := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨⟨c, v⟩, _, rfl⟩
    let z : Lattice d := fun j => ((embCoreSite ℓ' R m L c v j).val : ℤ)
    have hto1 : toTorus L z = embCoreSite ℓ' R m L c v := by
      funext j
      dsimp only [toTorus, z]
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hto2 : toTorus L (z + r) = embCoreSite ℓ' R m L c v + tr := by
      funext j
      simp only [toTorus, Pi.add_apply, z, tr, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hz_box : ∀ j : Fin d, 0 ≤ z j ∧ z j < (L : ℤ) ∧ 0 ≤ z j + r j ∧ z j + r j < (L : ℤ) := by
      intro j
      obtain ⟨h0, h1⟩ := hemb_int c v j
      exact ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (ZMod.val_lt _), h0, h1⟩
    have hpair := sys.restrict_pair ω L hL3 z r hz_box
    dsimp only [pairHeavyFinite] at hpair
    simp only [hto1, hto2] at hpair
    have hh1 := sys.restrict_heavy ω L hL3 (embCoreSite ℓ' R m L c v)
    have hh2 := sys.restrict_heavy ω L hL3 (embCoreSite ℓ' R m L c v + tr)
    have hpoint :
        ∀ W : Finset (Torus d L),
          (if (embCoreSite ℓ' R m L c v ∈ W ↔
              (embCoreSite ℓ' R m L c v + tr) ∉ W) then f.heavyLaw W else 0) =
            (if embCoreSite ℓ' R m L c v ∈ W then f.heavyLaw W else 0) +
            (if (embCoreSite ℓ' R m L c v + tr) ∈ W then f.heavyLaw W else 0) -
            2 * (if embCoreSite ℓ' R m L c v ∈ W ∧
                (embCoreSite ℓ' R m L c v + tr) ∈ W then f.heavyLaw W else 0) := by
      intro W
      by_cases h1 : embCoreSite ℓ' R m L c v ∈ W <;>
        by_cases h2 : (embCoreSite ℓ' R m L c v + tr) ∈ W <;> simp [h1, h2] <;> ring
    simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    change _ = 2 * sys.heavyDensity ω - 2 * sys.pairHeavy ω r
    dsimp only [f] at hh1 hh2 hpair ⊢
    rw [hh1, hh2, hpair]
    ring
  have hW_bound :
      ∀ W : Finset (Torus d L),
        ((allCores.filter (fun u => u ∈ W ↔ (u + tr) ∉ W)).card : ℝ) ≤
          4 * b * ((L ^ d : ℕ) : ℝ) +
            ((3 ^ d : ℕ) : ℝ) * ((ℓ' ^ d : ℕ) : ℝ) *
              (payCount hk0 (leafOf (s := s) hk0 M b W) : ℝ) :=
    coreSites_disagree_card_le hd hk hM hs hdiv hL_3ell b hb0 hb1 x y h2R
  have havg_eq :
      (allCores.card : ℝ) * disagreeProb sys ω x y =
        ∑ W : Finset (Torus d L),
          f.heavyLaw W * ((allCores.filter (fun u => u ∈ W ↔ (u + tr) ∉ W)).card : ℝ) := by
    calc
      (allCores.card : ℝ) * disagreeProb sys ω x y
        = ∑ u ∈ allCores, disagreeProb sys ω x y := by simp [nsmul_eq_mul]
      _ = ∑ u ∈ allCores,
            ∑ W : Finset (Torus d L),
              if (u ∈ W ↔ (u + tr) ∉ W) then f.heavyLaw W else 0 :=
            Finset.sum_congr rfl fun u hu => (hdisagree_site u hu).symm
      _ = ∑ W : Finset (Torus d L),
            ∑ u ∈ allCores,
              if (u ∈ W ↔ (u + tr) ∉ W) then f.heavyLaw W else 0 := Finset.sum_comm
      _ = ∑ W : Finset (Torus d L),
            f.heavyLaw W * ((allCores.filter (fun u => u ∈ W ↔ (u + tr) ∉ W)).card : ℝ) := by
            refine Finset.sum_congr rfl fun W _ => ?_
            rw [Finset.card_filter (fun u => u ∈ W ↔ (u + tr) ∉ W) allCores,
              Nat.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            split_ifs <;> simp
  have hexp_bound :
      (allCores.card : ℝ) * disagreeProb sys ω x y ≤
        4 * b * ((L ^ d : ℕ) : ℝ) +
          ((3 ^ d : ℕ) : ℝ) * ((ℓ' ^ d : ℕ) : ℝ) *
            ∑ W : Finset (Torus d L),
              f.heavyLaw W * (payCount hk0 (leafOf (s := s) hk0 M b W) : ℝ) := by
    rw [havg_eq]
    calc
      ∑ W : Finset (Torus d L),
          f.heavyLaw W * ((allCores.filter (fun u => u ∈ W ↔ (u + tr) ∉ W)).card : ℝ)
        ≤ ∑ W : Finset (Torus d L),
            f.heavyLaw W *
              (4 * b * ((L ^ d : ℕ) : ℝ) +
                ((3 ^ d : ℕ) : ℝ) * ((ℓ' ^ d : ℕ) : ℝ) *
                  (payCount hk0 (leafOf (s := s) hk0 M b W) : ℝ)) :=
          Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left (hW_bound W) (f.heavyLaw_nonneg W)
      _ = (∑ W : Finset (Torus d L), f.heavyLaw W) * (4 * b * ((L ^ d : ℕ) : ℝ)) +
            ((3 ^ d : ℕ) : ℝ) * ((ℓ' ^ d : ℕ) : ℝ) *
              ∑ W : Finset (Torus d L),
                f.heavyLaw W * (payCount hk0 (leafOf (s := s) hk0 M b W) : ℝ) := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun W _ => ?_
          ring
      _ = 4 * b * ((L ^ d : ℕ) : ℝ) +
            ((3 ^ d : ℕ) : ℝ) * ((ℓ' ^ d : ℕ) : ℝ) *
              ∑ W : Finset (Torus d L),
                f.heavyLaw W * (payCount hk0 (leafOf (s := s) hk0 M b W) : ℝ) := by
          rw [f.heavyLaw_sum, one_mul]
  have hL_pos : 0 < L := lt_of_lt_of_le (by decide) hL3
  have hN_pos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hL_pos d)
  have hdiv_N := div_le_div_of_nonneg_right hexp_bound hN_pos.le
  have hratio_eq :
      (allCores.card : ℝ) / ((L ^ d : ℕ) : ℝ) =
        (((levelSide s k - 2 * R : ℕ) : ℝ) / ((levelSide s k : ℕ) : ℝ)) ^ d := by
    rw [hallCores_card]
    have hmul_pow : m ^ d * ℓ' ^ d = L ^ d := by rw [← Nat.mul_pow, hmℓ]
    rw [← hmul_pow, ← hℓ'_eq]
    have hm_pos : (0 : ℝ) < ((m ^ d : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (pow_pos (Nat.pos_of_ne_zero (NeZero.ne m)) d)
    push_cast
    rw [div_pow]
    have hm_ne : (m : ℝ) ^ d ≠ 0 := by exact_mod_cast hm_pos.ne'
    exact mul_div_mul_left _ _ hm_ne
  have hlhs :
      ((allCores.card : ℝ) * disagreeProb sys ω x y) / ((L ^ d : ℕ) : ℝ) =
        ((((levelSide s k - 2 * R : ℕ) : ℝ) / ((levelSide s k : ℕ) : ℝ)) ^ d) *
          disagreeProb sys ω x y := by
    rw [← div_mul_eq_mul_div, hratio_eq]
  have hrhs :
      (4 * b * ((L ^ d : ℕ) : ℝ) +
          ((3 ^ d : ℕ) : ℝ) * ((ℓ' ^ d : ℕ) : ℝ) *
            ∑ W : Finset (Torus d L),
              f.heavyLaw W * (payCount hk0 (leafOf (s := s) hk0 M b W) : ℝ)) /
        ((L ^ d : ℕ) : ℝ) =
      4 * b +
        ((3 ^ d : ℕ) : ℝ) * (((levelSide s k ^ d : ℕ) : ℝ) / ((L ^ d : ℕ) : ℝ)) *
          ∑ W : Finset (Torus d L),
            f.heavyLaw W * (payCount hk0 (leafOf (s := s) hk0 M b W) : ℝ) := by
    rw [hℓ'_eq]
    have hN_ne : ((L ^ d : ℕ) : ℝ) ≠ 0 := hN_pos.ne'
    rw [add_div, mul_div_cancel_right₀ _ hN_ne]
    ring
  rwa [hlhs, hrhs] at hdiv_N

private lemma step1_coexistence_muh_diff_le {d L : ℕ} [NeZero L] (hL3 : 3 ≤ L)
    {U : Repulsion} {T : ℝ} (hT : 0 < T) (sys : InfiniteSystemInput d U T hT)
    (μ μL μh_star φ εk ν_11 : ℝ) (hεk_pos : 0 < εk) (hν_11_le : ν_11 ≤ 1 / 4)
    (htrans_11 : IsTransitionPoint d U T μ ν_11 μh_star)
    (hPL_ub : finitePressure d L U T μ μL ≤ -φ + 3 * εk)
    (Φe Φh : State d L U)
    (hg_Φe : heavyDensityFinite Φe ≤ 1 / 8)
    (hg_Φh : 7 / 8 ≤ heavyDensityFinite Φh)
    (hFE_Φe : freeEnergyFunc d L U T μ μL Φe ≤ φ * ((L ^ d : ℕ) : ℝ))
    (hFE_Φh : freeEnergyFunc d L U T μ μL Φh ≤ φ * ((L ^ d : ℕ) : ℝ))
    (hP_μL_diff : |finitePressure d L U T μ μL - pressure d U T μ μL| ≤ εk)
    (hP_star_diff : |finitePressure d L U T μ μh_star - pressure d U T μ μh_star| ≤ εk) :
    -finitePressure d L U T μ μL ≤ φ ∧ |μL - μh_star| ≤ 20 * εk := by
  let N : ℝ := ((L ^ d : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (pow_pos (by omega) d)
  have hneg_PL_le_phi : -finitePressure d L U T μ μL ≤ φ := by
    have h1 := freeEnergyFunc_ge_neg_finitePressure hL3 U T hT μ μL Φe
    have h2 : (-finitePressure d L U T μ μL) * N ≤ φ * N := le_trans h1 hFE_Φe
    exact le_of_mul_le_mul_right h2 hN_pos
  have hPL_ge_Φe :
      ∀ z : ℝ, -φ + (z - μL) * heavyDensityFinite Φe ≤ finitePressure d L U T μ z := by
    intro z
    have h1 := freeEnergyFunc_ge_neg_finitePressure hL3 U T hT μ z Φe
    rw [freeEnergyFunc_muh_shift U T μ μL z Φe] at h1
    change (-finitePressure d L U T μ z) * N ≤
      freeEnergyFunc d L U T μ μL Φe - (z - μL) * heavyDensityFinite Φe * N at h1
    have h2 : (-finitePressure d L U T μ z) * N ≤
        (φ - (z - μL) * heavyDensityFinite Φe) * N := by
      have hsub :
          freeEnergyFunc d L U T μ μL Φe - (z - μL) * heavyDensityFinite Φe * N ≤
            (φ - (z - μL) * heavyDensityFinite Φe) * N := by
        have hFE' : freeEnergyFunc d L U T μ μL Φe ≤ φ * N := hFE_Φe
        have hr : (φ - (z - μL) * heavyDensityFinite Φe) * N =
            φ * N - (z - μL) * heavyDensityFinite Φe * N := by ring
        rw [hr]
        exact sub_le_sub_right hFE' _
      exact le_trans h1 hsub
    have h3 := le_of_mul_le_mul_right h2 hN_pos
    linarith
  have hPL_ge_Φh :
      ∀ z : ℝ, -φ + (z - μL) * heavyDensityFinite Φh ≤ finitePressure d L U T μ z := by
    intro z
    have h1 := freeEnergyFunc_ge_neg_finitePressure hL3 U T hT μ z Φh
    rw [freeEnergyFunc_muh_shift U T μ μL z Φh] at h1
    change (-finitePressure d L U T μ z) * N ≤
      freeEnergyFunc d L U T μ μL Φh - (z - μL) * heavyDensityFinite Φh * N at h1
    have h2 : (-finitePressure d L U T μ z) * N ≤
        (φ - (z - μL) * heavyDensityFinite Φh) * N := by
      have hsub :
          freeEnergyFunc d L U T μ μL Φh - (z - μL) * heavyDensityFinite Φh * N ≤
            (φ - (z - μL) * heavyDensityFinite Φh) * N := by
        have hFE' : freeEnergyFunc d L U T μ μL Φh ≤ φ * N := hFE_Φh
        have hr : (φ - (z - μL) * heavyDensityFinite Φh) * N =
            φ * N - (z - μL) * heavyDensityFinite Φh * N := by ring
        rw [hr]
        exact sub_le_sub_right hFE' _
      exact le_trans h1 hsub
    have h3 := le_of_mul_le_mul_right h2 hN_pos
    linarith
  have hP_μL_bds := abs_le.mp hP_μL_diff
  have hP_star_bds := abs_le.mp hP_star_diff
  have hP_μL_ub : pressure d U T μ μL ≤ -φ + 4 * εk := by
    linarith [hPL_ub, hP_μL_bds.1]
  refine ⟨hneg_PL_le_phi, ?_⟩
  have hconvP := pressure_convex_muh hT sys μ
  rcases lt_trichotomy μh_star μL with hlt | heq | hgt
  · let mid : ℝ := (μh_star + μL) / 2
    obtain ⟨rh, hrh⟩ := convexOn_univ_exists_subgrad hconvP mid
    have hrh_ge : 3 / 4 ≤ rh := by
      have h1 := htrans_11.2.2.2 mid (by dsimp only [mid]; linarith) rh hrh
      linarith [hν_11_le]
    have hP_mono := (pressure_mono_lip hT sys μ μh_star mid
      (by dsimp only [mid]; linarith)).1
    have hP_sub := hrh μL
    have hP_lo : (3 / 8) * (μL - μh_star) ≤ pressure d U T μ μL - pressure d U T μ μh_star := by
      have hmid_diff : μL - mid = (μL - μh_star) / 2 := by dsimp only [mid]; ring
      rw [hmid_diff] at hP_sub
      have hmul_rh : (3 / 4) * ((μL - μh_star) / 2) ≤ rh * ((μL - μh_star) / 2) :=
        mul_le_mul_of_nonneg_right hrh_ge (by linarith)
      linarith [hP_mono, hP_sub, hmul_rh]
    have hPL_star := hPL_ge_Φe μh_star
    have hP_hi :
        pressure d U T μ μL - pressure d U T μ μh_star ≤
          5 * εk + (1 / 8) * (μL - μh_star) := by
      have hmul : (μL - μh_star) * heavyDensityFinite Φe ≤ (μL - μh_star) * (1 / 8) :=
        mul_le_mul_of_nonneg_left hg_Φe (by linarith)
      have hmul' : -(1 / 8) * (μL - μh_star) ≤ (μh_star - μL) * heavyDensityFinite Φe := by
        have hident : (μh_star - μL) * heavyDensityFinite Φe =
            -((μL - μh_star) * heavyDensityFinite Φe) := by ring
        rw [hident]
        linarith [hmul]
      linarith [hP_μL_ub, hP_star_bds.2, hPL_star, hmul']
    rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [heq.symm, sub_self, abs_zero]
    linarith [hεk_pos]
  · let mid : ℝ := (μL + μh_star) / 2
    obtain ⟨rh, hrh⟩ := convexOn_univ_exists_subgrad hconvP mid
    have hrh_le : rh ≤ 1 / 4 :=
      le_trans (htrans_11.2.2.1 mid (by dsimp only [mid]; linarith) rh hrh) hν_11_le
    have hP_lip := (pressure_mono_lip hT sys μ mid μh_star
      (by dsimp only [mid]; linarith)).2
    have hP_sub := hrh μL
    have hP_hi :
        pressure d U T μ μh_star - pressure d U T μ μL ≤ (5 / 8) * (μh_star - μL) := by
      have hmid1 : μL - mid = -((μh_star - μL) / 2) := by dsimp only [mid]; ring
      have hmid2 : μh_star - mid = (μh_star - μL) / 2 := by dsimp only [mid]; ring
      rw [hmid1, mul_neg] at hP_sub
      rw [hmid2] at hP_lip
      have hmul_rh : rh * ((μh_star - μL) / 2) ≤ (1 / 4) * ((μh_star - μL) / 2) :=
        mul_le_mul_of_nonneg_right hrh_le (by linarith)
      linarith [hP_sub, hP_lip, hmul_rh]
    have hPL_star := hPL_ge_Φh μh_star
    have hP_lo :
        (7 / 8) * (μh_star - μL) ≤
          pressure d U T μ μh_star - pressure d U T μ μL + 5 * εk := by
      have hmul' : (7 / 8) * (μh_star - μL) ≤ (μh_star - μL) * heavyDensityFinite Φh := by
        rw [mul_comm (μh_star - μL)]
        exact mul_le_mul_of_nonneg_right hg_Φh (by linarith)
      linarith [hP_μL_ub, hP_star_bds.2, hPL_star, hmul']
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith

private lemma step23_expected_pay_le {d L : ℕ} [NeZero L]
    (hd : 2 ≤ d) (hL3 : 3 ≤ L)
    {U : Repulsion} {T : ℝ} (hT : 0 < T) (sys : InfiniteSystemInput d U T hT)
    (μ μL μh_star φ K_pay errL δk C_bdry paySum : ℝ)
    (hK_pay_pos : 0 < K_pay)
    (ω' : sys.InfState) (hEq' : IsEquilibrium sys μ μh_star ω')
    (hC_bdry_L :
      freeEnergyFunc d L U T μ μh_star (sys.restrictToTorus ω' L hL3) ≤
        ((L ^ d : ℕ) : ℝ) *
            (sys.intrinsicFreeEnergy ω' - μ * sys.elecDensity ω' -
              μh_star * sys.heavyDensity ω') +
          C_bdry * ((L ^ (d - 1) : ℕ) : ℝ))
    (hbdry_L : max C_bdry 0 / (L : ℝ) ≤ T * δk)
    (herr_le : errL ≤ T * δk)
    (hlog2_N : (T * Real.log 2) / ((L ^ d : ℕ) : ℝ) ≤ T * δk)
    (hP_μL_diff : |finitePressure d L U T μ μL - pressure d U T μ μL| ≤ T * δk)
    (hneg_PL_le_phi : -finitePressure d L U T μ μL ≤ φ)
    (hμL_diff_bound : |μL - μh_star| ≤ 20 * (T * δk))
    (hmaster_f :
      φ * ((L ^ d : ℕ) : ℝ) + (K_pay / 2) * paySum -
          errL * ((L ^ d : ℕ) : ℝ) - T * Real.log 2 - T * δk * ((L ^ d : ℕ) : ℝ) ≤
        freeEnergyFunc d L U T μ μL (sys.restrictToTorus ω' L hL3)) :
    paySum ≤ (90 * T / K_pay) * δk * ((L ^ d : ℕ) : ℝ) := by
  let N : ℝ := ((L ^ d : ℕ) : ℝ)
  let εk : ℝ := T * δk
  let f : State d L U := sys.restrictToTorus ω' L hL3
  have hN_pos : 0 < N := Nat.cast_pos.mpr (pow_pos (by omega) d)
  have hFE_star :
      freeEnergyFunc d L U T μ μh_star f ≤ (-pressure d U T μ μh_star + εk) * N := by
    have hb1 := hC_bdry_L
    have heq_dens :
        sys.intrinsicFreeEnergy ω' - μ * sys.elecDensity ω' -
          μh_star * sys.heavyDensity ω' = -pressure d U T μ μh_star := hEq'
    rw [heq_dens] at hb1
    change freeEnergyFunc d L U T μ μh_star f ≤
      N * (-pressure d U T μ μh_star) + C_bdry * ((L ^ (d - 1) : ℕ) : ℝ) at hb1
    have hpow_eq : ((L ^ (d - 1) : ℕ) : ℝ) * (L : ℝ) = N := by
      dsimp only [N]
      have h1 : L ^ (d - 1) * L = L ^ d := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
      exact_mod_cast h1
    have hbdry_mul : C_bdry * ((L ^ (d - 1) : ℕ) : ℝ) ≤ εk * N := by
      have h1 : C_bdry ≤ max C_bdry 0 := le_max_left _ _
      have h2 : max C_bdry 0 ≤ εk * (L : ℝ) :=
        (div_le_iff₀ (Nat.cast_pos.mpr (by omega))).mp hbdry_L
      calc
        C_bdry * ((L ^ (d - 1) : ℕ) : ℝ)
          ≤ (εk * (L : ℝ)) * ((L ^ (d - 1) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (le_trans h1 h2) (Nat.cast_nonneg _)
        _ = εk * (((L ^ (d - 1) : ℕ) : ℝ) * (L : ℝ)) := by ring
        _ = εk * N := by rw [hpow_eq]
    have hlin : (-pressure d U T μ μh_star + εk) * N =
        N * (-pressure d U T μ μh_star) + εk * N := by ring
    linarith only [hb1, hbdry_mul, hlin]
  have hFE_μL : freeEnergyFunc d L U T μ μL f ≤ (φ + 42 * εk) * N := by
    rw [freeEnergyFunc_muh_shift U T μ μh_star μL f]
    change freeEnergyFunc d L U T μ μh_star f -
      (μL - μh_star) * heavyDensityFinite f * N ≤ (φ + 42 * εk) * N
    obtain ⟨hg0, hg1⟩ := heavyDensityFinite_mem_t13 f
    have hshift_le : -(μL - μh_star) * heavyDensityFinite f ≤ 20 * εk := by
      have h1 : |-(μL - μh_star) * heavyDensityFinite f| ≤ |μL - μh_star| * 1 := by
        rw [abs_mul, abs_neg, abs_of_nonneg hg0]
        exact mul_le_mul_of_nonneg_left hg1 (abs_nonneg _)
      have h2 := le_abs_self (-(μL - μh_star) * heavyDensityFinite f)
      linarith only [h1, h2, hμL_diff_bound]
    have hP_lip_star :
        -pressure d U T μ μh_star ≤ -pressure d U T μ μL + 20 * εk := by
      have h1 := (abs_le.mp (pressure_abs_sub_le hT sys μ μL μh_star)).2
      linarith only [h1, hμL_diff_bound]
    have hneg_P_μL : -pressure d U T μ μL ≤ φ + εk := by
      have h1 := (abs_le.mp hP_μL_diff).2
      linarith only [h1, hneg_PL_le_phi]
    have hP_N : (-pressure d U T μ μh_star + εk) * N ≤ (φ + 22 * εk) * N :=
      mul_le_mul_of_nonneg_right (by linarith only [hP_lip_star, hneg_P_μL]) hN_pos.le
    have hshift_N : (-(μL - μh_star) * heavyDensityFinite f) * N ≤ (20 * εk) * N :=
      mul_le_mul_of_nonneg_right hshift_le hN_pos.le
    have hcomb :
        ((-pressure d U T μ μh_star + εk) * N) + ((-(μL - μh_star) * heavyDensityFinite f) * N) =
          (-pressure d U T μ μh_star + εk) * N - (μL - μh_star) * heavyDensityFinite f * N := by
      ring
    have hrhs_eq : (φ + 22 * εk) * N + (20 * εk) * N = (φ + 42 * εk) * N := by ring
    linarith only [hFE_star, hP_N, hshift_N, hcomb, hrhs_eq]
  have hlog_mul : T * Real.log 2 ≤ εk * N := (div_le_iff₀ hN_pos).mp hlog2_N
  have herr_mul : errL * N ≤ εk * N := mul_le_mul_of_nonneg_right herr_le hN_pos.le
  have h1 : (K_pay / 2) * paySum ≤ 45 * (εk * N) := by
    have hm : φ * N + (K_pay / 2) * paySum - errL * N - T * Real.log 2 - εk * N ≤
        freeEnergyFunc d L U T μ μL f := hmaster_f
    have hexp_N : (φ + 42 * εk) * N = φ * N + 42 * (εk * N) := by ring
    linarith only [hm, hFE_μL, hlog_mul, herr_mul, hexp_N]
  have h2 : paySum ≤ (45 * (εk * N)) / (K_pay / 2) :=
    (le_div_iff₀ (by linarith only [hK_pay_pos])).mpr (by rwa [mul_comm])
  have h3 : (45 * (εk * N)) / (K_pay / 2) = (90 * T / K_pay) * δk * N := by
    dsimp only [εk]
    have hK2 : K_pay / 2 ≠ 0 := by linarith only [hK_pay_pos]
    have hKne : K_pay ≠ 0 := hK_pay_pos.ne'
    rw [div_eq_iff hK2]
    calc
      45 * (T * δk * N) = (90 * T) * (1 / 2) * δk * N := by ring
      _ = ((90 * T / K_pay) * K_pay) * (1 / 2) * δk * N := by rw [div_mul_cancel₀ _ hKne]
      _ = (90 * T / K_pay) * δk * N * (K_pay / 2) := by ring
  rwa [h3] at h2

private lemma step5_ergodic_dichotomy {d : ℕ} {U : Repulsion} {T : ℝ} (hT : 0 < T)
    (sys : InfiniteSystemInput d U T hT)
    (b : ℝ) (hb0 : 0 < b) (hb_le_16 : b ≤ 1 / 16)
    (ω' : sys.InfState)
    (hdisagree : ∀ x y : Lattice d, disagreeProb sys ω' x y ≤ 4 * b)
    (hErg' : sys.isErgodic ω') :
    sys.heavyDensity ω' ≤ 4 * b ∨ 1 - 4 * b ≤ sys.heavyDensity ω' := by
  let g : ℝ := sys.heavyDensity ω'
  have hces := sys.ergodic_cesaro ω' hErg'
  have hlim :
      Filter.Tendsto
        (fun R : ℕ =>
          let box : Finset (Lattice d) :=
            Fintype.piFinset fun _ : Fin d => Finset.Icc (-(R : ℤ)) (R : ℤ)
          2 * g - 2 * ((∑ r ∈ box, sys.pairHeavy ω' r) / (box.card : ℝ)))
        Filter.atTop (nhds (2 * g - 2 * g ^ 2)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul hces)
  have hbound_R :
      ∀ R : ℕ,
        let box : Finset (Lattice d) :=
          Fintype.piFinset fun _ : Fin d => Finset.Icc (-(R : ℤ)) (R : ℤ)
        2 * g - 2 * ((∑ r ∈ box, sys.pairHeavy ω' r) / (box.card : ℝ)) ≤ 4 * b := by
    intro R
    let box : Finset (Lattice d) :=
      Fintype.piFinset fun _ : Fin d => Finset.Icc (-(R : ℤ)) (R : ℤ)
    have h0_mem : (0 : Lattice d) ∈ box := by
      dsimp only [box]
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_Icc]
      exact ⟨by simp, by simp⟩
    have hcard_pos : (0 : ℝ) < (box.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0_mem⟩)
    have hsum_le :
        ∑ r ∈ box, (2 * g - 2 * sys.pairHeavy ω' r) ≤ ∑ _r ∈ box, (4 * b) := by
      refine Finset.sum_le_sum fun r _ => ?_
      have hd0 := hdisagree 0 r
      simpa [disagreeProb, g] using hd0
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      ← Finset.mul_sum] at hsum_le
    have hdiv := div_le_div_of_nonneg_right hsum_le hcard_pos.le
    have hne : (box.card : ℝ) ≠ 0 := hcard_pos.ne'
    have hlhs :
        ((box.card : ℝ) * (2 * g) - 2 * ∑ r ∈ box, sys.pairHeavy ω' r) / (box.card : ℝ) =
          2 * g - 2 * ((∑ r ∈ box, sys.pairHeavy ω' r) / (box.card : ℝ)) := by
      rw [sub_div, mul_div_cancel_left₀ (2 * g) hne, mul_div_assoc]
    have hrhs : ((box.card : ℝ) * (4 * b)) / (box.card : ℝ) = 4 * b :=
      mul_div_cancel_left₀ (4 * b) hne
    rwa [hlhs, hrhs] at hdiv
  have hquad : 2 * g - 2 * g ^ 2 ≤ 4 * b :=
    le_of_tendsto hlim (Filter.Eventually.of_forall hbound_R)
  by_contra hnot
  push_neg at hnot
  obtain ⟨hgt1, hlt2⟩ := hnot
  dsimp only [g] at hquad
  have hprod : 0 < (sys.heavyDensity ω' - 4 * b) * (1 - 4 * b - sys.heavyDensity ω') :=
    mul_pos (sub_pos.mpr hgt1) (sub_pos.mpr hlt2)
  have hb_prod : 0 ≤ b * (1 - 8 * b) :=
    mul_nonneg hb0.le (by linarith only [hb_le_16])
  have hid :
      (2 * sys.heavyDensity ω' - 2 * sys.heavyDensity ω' ^ 2) - 4 * b =
        2 * ((sys.heavyDensity ω' - 4 * b) * (1 - 4 * b - sys.heavyDensity ω')) +
          4 * (b * (1 - 8 * b)) := by ring
  linarith only [hquad, hprod, hb_prod, hid]

private lemma step5_ergodic_mixture {d : ℕ} (hd : 2 ≤ d)
    {U : Repulsion} {T : ℝ} (hT : 0 < T) (sys : InfiniteSystemInput d U T hT)
    (μ μh_star ν b : ℝ)
    (hμ_Ioo : μ ∈ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ)))
    (hν0 : 0 < ν) (hb_le_ν16 : b ≤ ν / 16)
    (hergodic_dichot :
      ∀ ω' : sys.InfState,
        IsEquilibrium sys μ μh_star ω' →
        sys.isErgodic ω' →
        sys.heavyDensity ω' ≤ 4 * b ∨ 1 - 4 * b ≤ sys.heavyDensity ω')
    (h33_subgrad :
      ∀ r_e r_h : ℝ,
        IsSubgrad2 (fun p : ℝ × ℝ => pressure d U T p.1 p.2) (μ, μh_star) (r_e, r_h) →
        |r_e - (1 - r_h) * freeDensity d μ| ≤ ν / 2)
    (ω : sys.InfState) (hEq : IsEquilibrium sys μ μh_star ω) :
    ∃ (θ : ℝ) (ωe ωh : sys.InfState),
      θ ∈ Set.Icc (0 : ℝ) 1 ∧
      IsEquilibrium sys μ μh_star ωe ∧
      IsEquilibrium sys μ μh_star ωh ∧
      (sys.heavyDensity ωe ≤ ν ∧ |sys.elecDensity ωe - freeDensity d μ| ≤ ν ∨ θ = 1) ∧
      (1 - ν ≤ sys.heavyDensity ωh ∧ sys.elecDensity ωh ≤ ν ∨ θ = 0) ∧
      ω = sys.mixState θ ωe ωh := by
  let S₁ : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 ≤ ν ∧ |q.1 - freeDensity d μ| ≤ ν}
  let S₂ : Set (ℝ × ℝ) := {q : ℝ × ℝ | 1 - ν ≤ q.2 ∧ q.1 ≤ ν}
  have hS₁_closed : IsClosed S₁ :=
    (isClosed_le continuous_snd continuous_const).inter
      (isClosed_le (continuous_fst.sub continuous_const).abs continuous_const)
  have hS₂_closed : IsClosed S₂ :=
    (isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_fst continuous_const)
  have hS₁_conv : Convex ℝ S₁ := by
    intro x hx y hy a₁ a₂ ha₁ ha₂ hab
    refine ⟨?_, ?_⟩
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      calc
        a₁ * x.2 + a₂ * y.2
          ≤ a₁ * ν + a₂ * ν := add_le_add
            (mul_le_mul_of_nonneg_left hx.1 ha₁) (mul_le_mul_of_nonneg_left hy.1 ha₂)
        _ = ν := by linear_combination ν * hab
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have hsplit :
          (a₁ * x.1 + a₂ * y.1) - freeDensity d μ =
            a₁ * (x.1 - freeDensity d μ) + a₂ * (y.1 - freeDensity d μ) := by
        linear_combination freeDensity d μ * hab
      rw [hsplit]
      calc
        |a₁ * (x.1 - freeDensity d μ) + a₂ * (y.1 - freeDensity d μ)|
          ≤ |a₁ * (x.1 - freeDensity d μ)| + |a₂ * (y.1 - freeDensity d μ)| := abs_add_le _ _
        _ = a₁ * |x.1 - freeDensity d μ| + a₂ * |y.1 - freeDensity d μ| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha₁, abs_of_nonneg ha₂]
        _ ≤ a₁ * ν + a₂ * ν := add_le_add
            (mul_le_mul_of_nonneg_left hx.2 ha₁) (mul_le_mul_of_nonneg_left hy.2 ha₂)
        _ = ν := by linear_combination ν * hab
  have hS₂_conv : Convex ℝ S₂ := by
    intro x hx y hy a₁ a₂ ha₁ ha₂ hab
    refine ⟨?_, ?_⟩
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      calc
        1 - ν = a₁ * (1 - ν) + a₂ * (1 - ν) := by linear_combination (1 - ν) * hab.symm
        _ ≤ a₁ * x.2 + a₂ * y.2 := add_le_add
            (mul_le_mul_of_nonneg_left hx.1 ha₁) (mul_le_mul_of_nonneg_left hy.1 ha₂)
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      calc
        a₁ * x.1 + a₂ * y.1
          ≤ a₁ * ν + a₂ * ν := add_le_add
            (mul_le_mul_of_nonneg_left hx.2 ha₁) (mul_le_mul_of_nonneg_left hy.2 ha₂)
        _ = ν := by linear_combination ν * hab
  have hn_mem : freeDensity d μ ∈ Set.Ioo (0 : ℝ) 1 :=
    (free_band_properties d hd).2.2.1 μ hμ_Ioo
  have herg_part :
      ∀ ω' : sys.InfState,
        sys.intrinsicFreeEnergy ω' - μ * sys.elecDensity ω' -
            μh_star * sys.heavyDensity ω' = -pressure d U T μ μh_star →
        sys.isErgodic ω' →
        (sys.elecDensity ω', sys.heavyDensity ω') ∈ S₁ ∨
        (sys.elecDensity ω', sys.heavyDensity ω') ∈ S₂ := by
    intro ω' hEq' hErg'
    have hsubgrad :
        IsSubgrad2 (fun p : ℝ × ℝ => pressure d U T p.1 p.2) (μ, μh_star)
          (sys.elecDensity ω', sys.heavyDensity ω') := by
      intro q
      have hlow := universal_inf_variational_lower hT sys ω' q.1 q.2
      dsimp only [freeEnergyDensity] at hlow
      change pressure d U T μ μh_star + sys.elecDensity ω' * (q.1 - μ) +
        sys.heavyDensity ω' * (q.2 - μh_star) ≤ pressure d U T q.1 q.2
      have hring :
          sys.elecDensity ω' * (q.1 - μ) + sys.heavyDensity ω' * (q.2 - μh_star) =
            (q.1 * sys.elecDensity ω' - μ * sys.elecDensity ω') +
              (q.2 * sys.heavyDensity ω' - μh_star * sys.heavyDensity ω') := by ring
      rw [add_assoc, hring]
      linarith [hEq', hlow]
    have hdens_rel := h33_subgrad (sys.elecDensity ω') (sys.heavyDensity ω') hsubgrad
    obtain ⟨hgh0, hgh1⟩ := sys.heavyDensity_mem ω'
    rcases hergodic_dichot ω' hEq' hErg' with hle | hge
    · refine Or.inl ⟨by linarith [hle, hb_le_ν16, hν0], ?_⟩
      have hle_ν2 : sys.heavyDensity ω' ≤ ν / 2 := by linarith [hle, hb_le_ν16, hν0]
      have htri :=
        abs_add_le
          (sys.elecDensity ω' - (1 - sys.heavyDensity ω') * freeDensity d μ)
          (-sys.heavyDensity ω' * freeDensity d μ)
      have hident :
          (sys.elecDensity ω' - (1 - sys.heavyDensity ω') * freeDensity d μ) +
            (-sys.heavyDensity ω' * freeDensity d μ) =
            sys.elecDensity ω' - freeDensity d μ := by ring
      rw [hident] at htri
      have hprod : |-sys.heavyDensity ω' * freeDensity d μ| ≤ ν / 2 := by
        rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg hgh0, abs_of_pos hn_mem.1]
        calc
          sys.heavyDensity ω' * freeDensity d μ
            ≤ sys.heavyDensity ω' * 1 := mul_le_mul_of_nonneg_left hn_mem.2.le hgh0
          _ ≤ ν / 2 := by linarith [hle_ν2]
      linarith [htri, hdens_rel, hprod]
    · refine Or.inr ⟨by linarith [hge, hb_le_ν16, hν0], ?_⟩
      have hge_ν2 : 1 - ν / 2 ≤ sys.heavyDensity ω' := by linarith [hge, hb_le_ν16, hν0]
      have h1 := (abs_le.mp hdens_rel).2
      have h2 : (1 - sys.heavyDensity ω') * freeDensity d μ ≤ ν / 2 := by
        calc
          (1 - sys.heavyDensity ω') * freeDensity d μ
            ≤ (1 - sys.heavyDensity ω') * 1 :=
              mul_le_mul_of_nonneg_left hn_mem.2.le (sub_nonneg.mpr hgh1)
          _ ≤ ν / 2 := by linarith [hge_ν2]
      linarith [h1, h2]
  obtain ⟨θ, ωe, ωh, hθ, hEq_e, hEq_h, hS₁_e, hS₂_h, hmix⟩ :=
    sys.ergodic_decomp μ μh_star ω hEq S₁ S₂
      hS₁_closed hS₁_conv hS₂_closed hS₂_conv herg_part
  refine ⟨θ, ωe, ωh, hθ, hEq_e, hEq_h, ?_, ?_, hmix⟩
  · rcases hS₁_e with ⟨h1, h2⟩ | h1
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr h1
  · rcases hS₂_h with ⟨h1, h2⟩ | h1
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr h1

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
                    ω = (sys U T hT).mixState θ ωe ωh) := by
  obtain ⟨b_star, c₀, U₀_61, hb_star0, hb_star1, hc₀, hU₀_61, h61_main⟩ :=
    proposition_6_1 d hd K hK_comp hK_sub hEnt
  obtain ⟨U₀_11, hU₀_11, h11_main⟩ := theorem_1_1 d hd K hK_comp hK_sub hEnt hConv sys
  obtain ⟨U₁, hU₁, h33_main⟩ := lemma_3_3 d hd K hK_comp hK_sub hConv sys
  obtain ⟨C_31, hC_31, h31_main⟩ := lemma_3_1 d hd K hK_comp hK_sub
  let U₀ : ℝ := max (max U₀_61 U₀_11) (max U₁ C_31)
  have hU₀_pos : 0 < U₀ := lt_of_lt_of_le hU₀_61 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨U₀, hU₀_pos, fun ν hν0 hν1 => ?_⟩
  let b : ℝ := min b_star (ν / 16)
  have hb0 : 0 < b := lt_min hb_star0 (by linarith)
  have hb_le_star : b ≤ b_star := min_le_left _ _
  have hb_le_16 : b ≤ 1 / 16 := le_trans hb_le_star hb_star1
  have hb_le_ν16 : b ≤ ν / 16 := min_le_right _ _
  obtain ⟨_w, M, s, η₀, _hw, hM, hs, _hws, hη₀_pos, hη₀_le, h61_b⟩ := h61_main b hb0 hb_le_star
  have hs1 : 1 ≤ s := by omega
  have hs2 : 2 ≤ s := by omega
  obtain ⟨β₀, δ, hβ₀_pos, _hδ_anti, hδ_lim, h71_main⟩ :=
    proposition_7_1 d hd b hb0 hb_le_16 M s hM hs
  let K_pay : ℝ := c₀ * (b ^ (((d : ℝ) - 1) / (d : ℝ))) * ((s ^ (d - 1) : ℕ) : ℝ)
  have hK_pay_pos : 0 < K_pay := by
    dsimp [K_pay]
    have hbp : 0 < b ^ (((d : ℝ) - 1) / (d : ℝ)) := Real.rpow_pos_of_pos hb0 _
    have hsp : (0 : ℝ) < ((s ^ (d - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (by omega) _)
    positivity
  let η : ℝ := min η₀ ((1 / 16 : ℝ) / ((C_31 + 1) * (s : ℝ)))
  have hη_pos : 0 < η := by
    refine lt_min hη₀_pos ?_
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hη_le_η₀ : η ≤ η₀ := min_le_left _ _
  have hη_le_bs : η ≤ b / (4 * (s : ℝ)) := le_trans hη_le_η₀ hη₀_le
  have hCsη_le : C_31 * (s : ℝ) * η ≤ 1 / 16 := by
    have h1 : η ≤ (1 / 16 : ℝ) / ((C_31 + 1) * (s : ℝ)) := min_le_right _ _
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden_pos : 0 < (C_31 + 1) * (s : ℝ) := by positivity
    have h2 : ((C_31 + 1) * (s : ℝ)) * η ≤ 1 / 16 := by
      have := mul_le_mul_of_nonneg_left h1 hden_pos.le
      rwa [mul_div_cancel₀ _ hden_pos.ne'] at this
    have h3 : 0 ≤ (s : ℝ) * η := mul_nonneg hs_pos.le hη_pos.le
    have h4 : ((C_31 + 1) * (s : ℝ)) * η = C_31 * (s : ℝ) * η + (s : ℝ) * η := by ring
    linarith [h2, h3, h4]
  obtain ⟨L₀_31, hL₀_31, h31_b⟩ := h31_main b hb0 hb_le_16 s hs1 η hη_pos hη_le_bs
  let ν_11 : ℝ := min (η / 2) (ν / 2)
  have hν_11_pos : 0 < ν_11 := lt_min (by linarith) (by linarith)
  have hν_11_le : ν_11 ≤ 1 / 4 := le_trans (min_le_right _ _) (by linarith)
  obtain ⟨T₀_11, hT₀_11, h11_ν⟩ := h11_main ν_11 hν_11_pos hν_11_le
  obtain ⟨T₁_33, hT₁_33, h33_ν⟩ := h33_main (ν / 2) (by linarith)
  let T₀ : ℝ := min (min (η / 8) (K_pay / (2 * β₀))) (min T₀_11 T₁_33)
  have hT₀_pos : 0 < T₀ := by
    refine lt_min (lt_min (by linarith) (div_pos hK_pay_pos (by positivity))) (lt_min hT₀_11 hT₁_33)
  refine ⟨T₀, hT₀_pos, fun μ hμ U hU T hT hT_le => ?_⟩
  have hU_61 : U.ge U₀_61 :=
    repulsion_ge_mono (le_trans (le_max_left _ _) (le_max_left _ _)) hU
  have hU_11 : U.ge U₀_11 :=
    repulsion_ge_mono (le_trans (le_max_right _ _) (le_max_left _ _)) hU
  have hU_33 : U.ge U₁ :=
    repulsion_ge_mono (le_trans (le_max_left _ _) (le_max_right _ _)) hU
  have hU_31 : U.ge C_31 :=
    repulsion_ge_mono (le_trans (le_max_right _ _) (le_max_right _ _)) hU
  have hT_η8 : T ≤ η / 8 := le_trans hT_le (le_trans (min_le_left _ _) (min_le_left _ _))
  have hT_β : T ≤ K_pay / (2 * β₀) :=
    le_trans hT_le (le_trans (min_le_left _ _) (min_le_right _ _))
  have hT_11 : T ≤ T₀_11 := le_trans hT_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hT_33 : T ≤ T₁_33 := le_trans hT_le (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨μh_star, htrans_11, _⟩ := h11_ν μ hμ U hU_11 T hT hT_11
  have htrans_ν : IsTransitionPoint d U T μ ν μh_star :=
    isTransitionPoint_mono (le_trans (min_le_right _ _) (by linarith)) htrans_11
  let β : ℝ := K_pay / (2 * T)
  have hβ_ge : β₀ ≤ β := by
    dsimp [β]
    have h2T : 0 < 2 * T := by linarith
    rw [le_div_iff₀ h2T]
    have hmul := mul_le_mul_of_nonneg_left hT_β (by positivity : 0 ≤ 2 * β₀)
    have h2β : 2 * β₀ ≠ 0 := by positivity
    have hrhs : (2 * β₀) * (K_pay / (2 * β₀)) = K_pay := mul_div_cancel₀ K_pay h2β
    linarith
  have hdisagree_4b :
      ∀ ω' : (sys U T hT).InfState,
        IsEquilibrium (sys U T hT) μ μh_star ω' →
        ∀ x y : Lattice d, disagreeProb (sys U T hT) ω' x y ≤ 4 * b := by
    intro ω' hEq' x y
    let R : ℕ := l1Dist y x
    let δ' (k : ℕ) : ℝ :=
      max (δ k β) (1 / (((k : ℝ) + 1) * (((levelSide s k) ^ d : ℕ) : ℝ)))
    let xk (k : ℕ) : ℝ := (((levelSide s k) ^ d : ℕ) : ℝ) * δ' k
    have hxk_lim : Filter.Tendsto xk Filter.atTop (nhds 0) := by
      have hxk_eq :
          xk = fun k : ℕ =>
            max ((((levelSide s k) ^ d : ℕ) : ℝ) * δ k β) (1 / ((k : ℝ) + 1)) := by
        funext k
        dsimp [xk, δ']
        have hpos : (0 : ℝ) < (((levelSide s k) ^ d : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (pow_pos (levelSide_pos hs1 k) d)
        rw [mul_max_of_nonneg _ _ hpos.le]
        congr 1
        have hne : (((levelSide s k) ^ d : ℕ) : ℝ) ≠ 0 := hpos.ne'
        simp only [one_div]
        rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      rw [hxk_eq]
      have h1 := hδ_lim β hβ_ge
      have h2 : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      simpa using h1.max h2
    have hell_top : Filter.Tendsto (fun k : ℕ => (levelSide s k : ℝ)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
      exact Nat.cast_le.mpr (levelSide_ge_idx hs2 k)
    have hratio_lim :
        Filter.Tendsto
          (fun k : ℕ => ((((levelSide s k - 2 * R : ℕ) : ℝ) / ((levelSide s k : ℕ) : ℝ)) ^ d))
          Filter.atTop (nhds 1) := by
      have h1 :
          Filter.Tendsto (fun k : ℕ => 1 - ((2 * R : ℕ) : ℝ) / (levelSide s k : ℝ))
            Filter.atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hell_top)
      rw [sub_zero] at h1
      have hpow :
          Filter.Tendsto (fun k : ℕ => (1 - ((2 * R : ℕ) : ℝ) / (levelSide s k : ℝ)) ^ d)
            Filter.atTop (nhds (1 ^ d)) := h1.pow d
      rw [one_pow] at hpow
      refine hpow.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (2 * R)] with k hk_gt
      have hle : 2 * R ≤ levelSide s k := le_trans hk_gt.le (levelSide_ge_idx hs2 k)
      have hpos : (0 : ℝ) < (levelSide s k : ℝ) :=
        Nat.cast_pos.mpr (levelSide_pos hs1 k)
      congr 1
      rw [Nat.cast_sub hle, sub_div, div_self hpos.ne']
    obtain ⟨C_bdry, hC_bdry⟩ := (sys U T hT).restrict_freeEnergy_le ω' μ μh_star
    have hev_k :
        ∀ᶠ k : ℕ in Filter.atTop,
          ((((levelSide s k - 2 * R : ℕ) : ℝ) / ((levelSide s k : ℕ) : ℝ)) ^ d) *
              disagreeProb (sys U T hT) ω' x y ≤
            4 * b + ((3 ^ d : ℕ) : ℝ) * (90 * T / K_pay) * xk k := by
      filter_upwards [Filter.eventually_ge_atTop (max 2 (2 * R + 1))] with k hk_max
      have hk : 2 ≤ k := le_trans (le_max_left _ _) hk_max
      have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
      have h2R : 2 * R < levelSide s k :=
        lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hk_max))
          (levelSide_ge_idx hs2 k)
      have hδ'_pos : 0 < δ' k := by
        refine lt_of_lt_of_le ?_ (le_max_right _ _)
        have hpos : (0 : ℝ) < (((levelSide s k) ^ d : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (pow_pos (levelSide_pos hs1 k) d)
        positivity
      let εk : ℝ := T * δ' k
      have hεk_pos : 0 < εk := mul_pos hT hδ'_pos
      obtain ⟨L₀_61, err_61, _hL₀_61_3, herr_61, h61_k⟩ :=
        h61_b μ hμ U hU_61 η hη_pos hη_le_η₀ T hT hT_η8 k hk
      have hev_L :
          ∀ᶠ (L : ℕ) in Filter.atTop,
            L₀_31 ≤ L ∧
            L₀_61 ≤ L ∧
            err_61 L ≤ εk ∧
            (∀ (hL : 3 ≤ L),
              letI : NeZero L := neZeroOfThreeLe hL
              ∀ z ∈ Set.Icc (freePressureZero d μ - η) (freePressureZero d μ + η),
                |finitePressure d L U T μ z - pressure d U T μ z| ≤ εk) ∧
            (T * Real.log 2) / (L : ℝ) ≤ εk ∧
            max C_bdry 0 / (L : ℝ) ≤ εk := by
        refine (Filter.eventually_ge_atTop L₀_31).and <|
          (Filter.eventually_ge_atTop L₀_61).and <|
          (herr_61.eventually (Iic_mem_nhds hεk_pos)).and <|
          (pressure_uniform_Icc hT (sys U T hT) μ
            (freePressureZero d μ - η) (freePressureZero d μ + η) εk (by linarith) hεk_pos).and <|
          (((tendsto_const_nhds (x := T * Real.log 2)).div_atTop
            tendsto_natCast_atTop_atTop).eventually (Iic_mem_nhds hεk_pos)).and <|
          (((tendsto_const_nhds (x := max C_bdry 0)).div_atTop
            tendsto_natCast_atTop_atTop).eventually (Iic_mem_nhds hεk_pos))
      obtain ⟨L_min, hL_min⟩ := Filter.eventually_atTop.mp hev_L
      let L : ℕ := (max L_min 3) * levelSide s k
      have hell_ge1 : 1 ≤ levelSide s k := le_trans hs1 (levelSide_ge_self hs1 k)
      have hL_ge_min : L_min ≤ L :=
        le_trans (le_max_left L_min 3) (Nat.le_mul_of_pos_right _ hell_ge1)
      have hL_3ell : 3 * levelSide s k ≤ L := Nat.mul_le_mul_right _ (le_max_right L_min 3)
      have hL3 : 3 ≤ L := le_trans (Nat.le_mul_of_pos_right 3 hell_ge1) hL_3ell
      have hdiv : levelSide s k ∣ L := Nat.dvd_mul_left _ _
      letI : NeZero L := neZeroOfThreeLe hL3
      letI : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1)) := mkGridNeZero hs1 hL_3ell
      obtain ⟨hL_31, hL_61, herr_le, hP_unif_hL, hlog2_L, hbdry_L⟩ := hL_min L hL_ge_min
      have hP_unif := hP_unif_hL hL3
      obtain ⟨μL, hμL_η, hphi_eq, _hphi_lo, _hphi_hi, ⟨Φe, hΦe⟩, ⟨Φh, hΦh⟩, hΦe_prop, hΦh_prop⟩ :=
        h31_b μ hμ U hU_31 T hT hT_η8 L hL_31
      let φ : ℝ := phiE d L U T μ μL b s
      let N : ℝ := ((L ^ d : ℕ) : ℝ)
      have hN_pos : 0 < N := Nat.cast_pos.mpr (pow_pos (by omega) d)
      have hL_le_N : (L : ℝ) ≤ N := by
        have h1 : L ^ 1 ≤ L ^ d := Nat.pow_le_pow_right (by omega) (by omega)
        simpa [N] using (Nat.cast_le (α := ℝ)).mpr h1
      have hlog2_N : (T * Real.log 2) / N ≤ εk := by
        have hnum_nonneg : 0 ≤ T * Real.log 2 := mul_nonneg hT.le (Real.log_pos one_lt_two).le
        have hL_pos_real : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
        exact le_trans (div_le_div_of_nonneg_left hnum_nonneg hL_pos_real hL_le_N) hlog2_L
      have h71_L :
          letI := Classical.decEq (Leaf d s k L)
          let allLeaves : Finset (Leaf d s k L) := Finset.univ.image (leafOf hk0 M b)
          Real.log (∑ lam ∈ allLeaves, Real.exp (-(K_pay / (2 * T)) * (payCount hk0 lam : ℝ))) ≤
            Real.log 2 + δ' k * N := by
        have h71_raw := h71_main β hβ_ge k hk L hdiv hL_3ell
        have hδ_le : δ k β * ((L ^ d : ℕ) : ℝ) ≤ δ' k * N :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hN_pos.le
        exact le_trans h71_raw (by linarith)
      have hmaster :
          ∀ g : State d L U,
            φ * N +
                (K_pay / 2) *
                  (∑ W : Finset (Torus d L),
                    g.heavyLaw W * (payCount hk0 (leafOf (s := s) hk0 M b W) : ℝ)) -
                err_61 L * N - T * Real.log 2 - T * δ' k * N ≤
              freeEnergyFunc d L U T μ μL g :=
        leaf_master_inequality (d := d) (L := L) (s := s) (k := k) (M := M)
          hk U T μ μL b φ K_pay (err_61 L) (δ' k) hT
          (h61_k L hL_61 hdiv μL hμL_η hphi_eq) h71_L
      -- Step 1: |μL - μh_star| ≤ 20 * εk
      obtain ⟨f_gibbs, hf_gibbs, _⟩ := exists_finitePressure_minimizer (d := d) hL3 U T hT μ μL
      have hPL_ub : finitePressure d L U T μ μL ≤ -φ + 3 * εk := by
        have hm_g := hmaster f_gibbs
        have hpay_nonneg :
            0 ≤ (K_pay / 2) *
              ∑ W : Finset (Torus d L),
                f_gibbs.heavyLaw W * (payCount hk0 (leafOf (s := s) hk0 M b W) : ℝ) :=
          mul_nonneg (by linarith only [hK_pay_pos])
            (Finset.sum_nonneg fun W _ => mul_nonneg (f_gibbs.heavyLaw_nonneg W) (Nat.cast_nonneg _))
        have hf_gibbs_N :
            freeEnergyFunc d L U T μ μL f_gibbs = (-finitePressure d L U T μ μL) * N := hf_gibbs
        rw [hf_gibbs_N] at hm_g
        have hlog_mul : T * Real.log 2 ≤ εk * N := (div_le_iff₀ hN_pos).mp hlog2_N
        have herr_mul : err_61 L * N ≤ εk * N := mul_le_mul_of_nonneg_right herr_le hN_pos.le
        have hsum_le : (φ - 3 * εk) * N ≤ (-finitePressure d L U T μ μL) * N := by
          have hlin : (φ - 3 * εk) * N = φ * N - 3 * (εk * N) := by ring
          have hεN : T * δ' k * N = εk * N := rfl
          rw [hlin]
          rw [hεN] at hm_g
          linarith only [hm_g, hpay_nonneg, hlog_mul, herr_mul]
        have hle := le_of_mul_le_mul_right hsum_le hN_pos
        linarith only [hle]
      have hg_Φe : heavyDensityFinite Φe ≤ 1 / 8 := by
        have h1 := (hΦe_prop Φe hΦe).1
        linarith only [h1, hb_le_ν16, hν1, hCsη_le]
      have hg_Φh : 7 / 8 ≤ heavyDensityFinite Φh := by
        have h1 := (hΦh_prop Φh hΦh).1
        linarith only [h1, hb_le_ν16, hν1, hCsη_le]
      have hFE_Φe : freeEnergyFunc d L U T μ μL Φe ≤ φ * N := by
        have h1 : restrictedFe d L U T μ μL b s Φe = φ * N :=
          (div_eq_iff hN_pos.ne').mp hΦe
        have hpen : 0 ≤ (N / (s : ℝ)) * max 0 (heavyDensityFinite Φe - 3 * b) :=
          mul_nonneg (div_nonneg hN_pos.le (Nat.cast_nonneg _)) (le_max_left _ _)
        dsimp only [restrictedFe] at h1
        change freeEnergyFunc d L U T μ μL Φe +
          (N / (s : ℝ)) * max 0 (heavyDensityFinite Φe - 3 * b) = φ * N at h1
        linarith only [h1, hpen]
      have hFE_Φh : freeEnergyFunc d L U T μ μL Φh ≤ φ * N := by
        have h1 : restrictedFh d L U T μ μL b s Φh = φ * N :=
          (div_eq_iff hN_pos.ne').mp (hΦh.trans hphi_eq.symm)
        have hpen : 0 ≤ (N / (s : ℝ)) * max 0 (1 - 3 * b - heavyDensityFinite Φh) :=
          mul_nonneg (div_nonneg hN_pos.le (Nat.cast_nonneg _)) (le_max_left _ _)
        dsimp only [restrictedFh] at h1
        change freeEnergyFunc d L U T μ μL Φh +
          (N / (s : ℝ)) * max 0 (1 - 3 * b - heavyDensityFinite Φh) = φ * N at h1
        linarith only [h1, hpen]
      have hμL_Icc : μL ∈ Set.Icc (freePressureZero d μ - η) (freePressureZero d μ + η) := by
        have h1 := abs_le.mp hμL_η
        exact ⟨by linarith only [h1.1], by linarith only [h1.2]⟩
      have hμstar_Icc :
          μh_star ∈ Set.Icc (freePressureZero d μ - η) (freePressureZero d μ + η) := by
        have h1 : |μh_star - freePressureZero d μ| ≤ η / 2 :=
          le_trans htrans_11.1 (min_le_left _ _)
        have h2 := abs_le.mp h1
        exact ⟨by linarith only [h2.1, hη_pos], by linarith only [h2.2, hη_pos]⟩
      obtain ⟨hneg_PL_le_phi, hμL_diff_bound⟩ :=
        step1_coexistence_muh_diff_le hL3 hT (sys U T hT) μ μL μh_star φ εk ν_11
          hεk_pos hν_11_le htrans_11 hPL_ub Φe Φh hg_Φe hg_Φh hFE_Φe hFE_Φh
          (hP_unif μL hμL_Icc) (hP_unif μh_star hμstar_Icc)
      -- Steps 2 & 3: bound E_f[Pay]
      let f : State d L U := (sys U T hT).restrictToTorus ω' L hL3
      have hpay_ub :
          (∑ W : Finset (Torus d L),
              f.heavyLaw W * (payCount hk0 (leafOf (s := s) hk0 M b W) : ℝ)) ≤
            (90 * T / K_pay) * δ' k * N :=
        step23_expected_pay_le hd hL3 hT (sys U T hT) μ μL μh_star φ K_pay (err_61 L) (δ' k) C_bdry
          (∑ W : Finset (Torus d L),
            f.heavyLaw W * (payCount hk0 (leafOf (s := s) hk0 M b W) : ℝ))
          hK_pay_pos ω' hEq' (hC_bdry L hL3) hbdry_L herr_le hlog2_N
          (hP_unif μL hμL_Icc) hneg_PL_le_phi hμL_diff_bound (hmaster f)
      -- Step 4: apply coreSites_step4_bound
      have hstep4 :=
        coreSites_step4_bound (d := d) (s := s) (k := k) (L := L) (M := M)
          hT hd hk hL3 hM hs hdiv hL_3ell b hb0 hb_le_16 (sys U T hT) ω' x y h2R
      have hrhs_le :
          ((3 ^ d : ℕ) : ℝ) * (((levelSide s k ^ d : ℕ) : ℝ) / N) *
              (∑ W : Finset (Torus d L),
                f.heavyLaw W * (payCount hk0 (leafOf (s := s) hk0 M b W) : ℝ)) ≤
            ((3 ^ d : ℕ) : ℝ) * (90 * T / K_pay) * xk k := by
        have hcoeff_nonneg :
            0 ≤ ((3 ^ d : ℕ) : ℝ) * (((levelSide s k ^ d : ℕ) : ℝ) / N) :=
          mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) hN_pos.le)
        have hN_ne : N ≠ 0 := hN_pos.ne'
        calc
          ((3 ^ d : ℕ) : ℝ) * (((levelSide s k ^ d : ℕ) : ℝ) / N) *
              (∑ W : Finset (Torus d L),
                f.heavyLaw W * (payCount hk0 (leafOf (s := s) hk0 M b W) : ℝ))
            ≤ ((3 ^ d : ℕ) : ℝ) * (((levelSide s k ^ d : ℕ) : ℝ) / N) *
                ((90 * T / K_pay) * δ' k * N) :=
              mul_le_mul_of_nonneg_left hpay_ub hcoeff_nonneg
          _ = ((3 ^ d : ℕ) : ℝ) * (90 * T / K_pay) *
                ((((levelSide s k ^ d : ℕ) : ℝ) / N) * N) * δ' k := by ring
          _ = ((3 ^ d : ℕ) : ℝ) * (90 * T / K_pay) * xk k := by
              dsimp only [xk]
              rw [div_mul_cancel₀ _ hN_ne]
              ring
      dsimp only [R, N, f] at hstep4 hrhs_le ⊢
      linarith only [hstep4, hrhs_le]
    have hlhs_lim :
        Filter.Tendsto
          (fun k : ℕ =>
            ((((levelSide s k - 2 * R : ℕ) : ℝ) / ((levelSide s k : ℕ) : ℝ)) ^ d) *
              disagreeProb (sys U T hT) ω' x y)
          Filter.atTop (nhds (disagreeProb (sys U T hT) ω' x y)) := by
      simpa using hratio_lim.mul (tendsto_const_nhds (x := disagreeProb (sys U T hT) ω' x y))
    have hrhs_lim :
        Filter.Tendsto
          (fun k : ℕ => 4 * b + ((3 ^ d : ℕ) : ℝ) * (90 * T / K_pay) * xk k)
          Filter.atTop (nhds (4 * b)) := by
      simpa using (tendsto_const_nhds (x := 4 * b)).add
        ((tendsto_const_nhds (x := ((3 ^ d : ℕ) : ℝ) * (90 * T / K_pay))).mul hxk_lim)
    exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hev_k
  -- Step 5: Ergodic dichotomy and ergodic decomposition
  have hergodic_dichot :
      ∀ ω' : (sys U T hT).InfState,
        IsEquilibrium (sys U T hT) μ μh_star ω' →
        (sys U T hT).isErgodic ω' →
        (sys U T hT).heavyDensity ω' ≤ 4 * b ∨ 1 - 4 * b ≤ (sys U T hT).heavyDensity ω' :=
    fun ω' hEq' hErg' =>
      step5_ergodic_dichotomy hT (sys U T hT) b hb0 hb_le_16 ω' (hdisagree_4b ω' hEq') hErg'
  refine ⟨μh_star, htrans_ν, fun ω hEq => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    have h1 := hdisagree_4b ω hEq x y
    linarith only [h1, hb_le_ν16, hν0]
  · intro hErg
    rcases hergodic_dichot ω hEq hErg with hle | hge
    · exact Or.inl (by linarith only [hle, hb_le_ν16, hν0])
    · exact Or.inr (by linarith only [hge, hb_le_ν16, hν0])
  · exact step5_ergodic_mixture hd hT (sys U T hT) μ μh_star ν b
      (hK_sub hμ) hν0 hb_le_ν16 hergodic_dichot
      (h33_ν μ hμ μh_star U hU_33 T hT hT_33).2 ω hEq

/-! ### Private Helpers for Theorem 1.3(b) and Equation (1.3) -/

private lemma continuous_binEnt : Continuous binEnt := by
  have h : binEnt = fun u : ℝ => -(u * Real.log u) - (1 - u) * Real.log (1 - u) := rfl
  rw [h]
  exact Real.continuous_mul_log.neg.sub
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))

private lemma binEnt_zero : binEnt 0 = 0 := by
  simp [binEnt]

private lemma scalar_fermiDirac_identity (e μ T : ℝ) (hT : 0 < T) :
    let fd : ℝ := (1 + Real.exp ((e - μ) / T))⁻¹
    (e - μ) * fd - T * binEnt fd = -T * Real.log (1 + Real.exp (-(e - μ) / T)) := by
  intro fd
  let x : ℝ := (e - μ) / T
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hden_pos : 0 < 1 + Real.exp x := by linarith
  have h1mp : 1 - fd = Real.exp x * (1 + Real.exp x)⁻¹ := by
    calc
      1 - fd = (1 + Real.exp x) * (1 + Real.exp x)⁻¹ - 1 * (1 + Real.exp x)⁻¹ := by
        dsimp [fd, x]
        rw [mul_inv_cancel₀ hden_pos.ne', one_mul]
      _ = Real.exp x * (1 + Real.exp x)⁻¹ := by ring
  have hlog_fd : Real.log fd = -Real.log (1 + Real.exp x) := by
    dsimp [fd, x]
    exact Real.log_inv _
  have hlog_1mp : Real.log (1 - fd) = x - Real.log (1 + Real.exp x) := by
    rw [h1mp, Real.log_mul hexp_pos.ne' (inv_ne_zero hden_pos.ne'), Real.log_exp, Real.log_inv]
    ring
  have hbin : binEnt fd = Real.log (1 + Real.exp x) - (1 - fd) * x := by
    dsimp [binEnt]
    rw [hlog_fd, hlog_1mp]
    ring
  have hex : e - μ = T * x := by
    dsimp [x]
    exact (mul_div_cancel₀ (e - μ) hT.ne').symm
  have hlog_neg : Real.log (1 + Real.exp (-(e - μ) / T)) = -x + Real.log (1 + Real.exp x) := by
    have hnx : -(e - μ) / T = -x := by dsimp [x]; ring
    rw [hnx]
    have hprod : 1 + Real.exp (-x) = Real.exp (-x) * (1 + Real.exp x) := by
      rw [mul_add, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero, add_comm]
    rw [hprod, Real.log_mul (Real.exp_pos (-x)).ne' hden_pos.ne', Real.log_exp]
  rw [hlog_neg, hbin, hex]
  ring

private lemma hermitian_fermiDirac_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (T : ℝ) (hT : 0 < T) (μ : ℝ) :
    let Γ : Matrix ι ι ℂ := cfc (fun e : ℝ => (1 + Real.exp ((e - μ) / T))⁻¹) H
    IsOneParticleDM Γ ∧
    (((H - (μ : ℂ) • (1 : Matrix ι ι ℂ)) * Γ).trace.re - T * trBinEnt Γ =
      -T * (cfc (fun e : ℝ => Real.log (1 + Real.exp (-(e - μ) / T))) H).trace.re) := by
  let fd : ℝ → ℝ := fun e => (1 + Real.exp ((e - μ) / T))⁻¹
  let fz : ℝ → ℝ := fun e => Real.log (1 + Real.exp (-(e - μ) / T))
  let Γ : Matrix ι ι ℂ := cfc fd H
  have hcont_fd : Continuous fd := by
    refine Continuous.inv₀ ?_ fun e => by linarith [Real.exp_pos ((e - μ) / T)]
    exact continuous_const.add (Real.continuous_exp.comp ((continuous_id.sub continuous_const).div_const T))
  have hfd_bounds : ∀ e : ℝ, 0 ≤ fd e ∧ fd e ≤ 1 := by
    intro e
    have hexp : 0 < Real.exp ((e - μ) / T) := Real.exp_pos _
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  let u := hH.eigenvectorUnitary
  let aut := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u
  have hΓ_eq : Γ = aut (Matrix.diagonal (fun i => ((fd (hH.eigenvalues i) : ℝ) : ℂ))) := by
    simpa [Γ, Matrix.IsHermitian.cfc, u, aut, Function.comp_def] using hH.cfc_eq fd
  have h1mΓ_eq :
      (1 : Matrix ι ι ℂ) - Γ =
        aut (Matrix.diagonal (fun i => ((1 - fd (hH.eigenvalues i) : ℝ) : ℂ))) := by
    have h1 : (1 : Matrix ι ι ℂ) = aut (Matrix.diagonal (fun _ : ι => (1 : ℂ))) := by
      rw [Matrix.diagonal_one, map_one]
    rw [hΓ_eq, h1, ← map_sub, Matrix.diagonal_sub]
    congr 2
    ext i
    push_cast
    ring
  have hpsd_aut :
      ∀ g : ι → ℝ, (∀ i, 0 ≤ g i) →
        (aut (Matrix.diagonal (fun i => ((g i : ℝ) : ℂ)))).PosSemidef := by
    intro g hg
    have hdiag : (Matrix.diagonal (fun i => ((g i : ℝ) : ℂ))).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (hg i)
    have hconj := hdiag.mul_mul_conjTranspose_same (u : Matrix ι ι ℂ)
    simpa [aut, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hconj
  have hDM : IsOneParticleDM Γ := by
    refine ⟨?_, ?_⟩
    · rw [hΓ_eq]
      exact hpsd_aut _ fun i => (hfd_bounds (hH.eigenvalues i)).1
    · rw [h1mΓ_eq]
      exact hpsd_aut _ fun i => sub_nonneg.mpr (hfd_bounds (hH.eigenvalues i)).2
  refine ⟨hDM, ?_⟩
  have htrace_aut : ∀ M : Matrix ι ι ℂ, (aut M).trace = M.trace := by
    intro M
    change ((u : Matrix ι ι ℂ) * M * star (u : Matrix ι ι ℂ)).trace = M.trace
    rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  have hH_eq : H = aut (Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ))) := by
    simpa [aut, u, Function.comp_def] using hH.spectral_theorem
  have hμ1_eq : (μ : ℂ) • (1 : Matrix ι ι ℂ) = aut (Matrix.diagonal (fun _ : ι => (μ : ℂ))) := by
    have h1 : (1 : Matrix ι ι ℂ) = aut (1 : Matrix ι ι ℂ) := (map_one aut).symm
    rw [h1, ← map_smul, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    congr 2
    ext i
    simp
  have hprod_eq :
      (H - (μ : ℂ) • (1 : Matrix ι ι ℂ)) * Γ =
        aut (Matrix.diagonal (fun i =>
          ((((hH.eigenvalues i - μ) * fd (hH.eigenvalues i) : ℝ)) : ℂ))) := by
    calc
      (H - (μ : ℂ) • (1 : Matrix ι ι ℂ)) * Γ
        = (aut (Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ))) -
            aut (Matrix.diagonal (fun _ : ι => (μ : ℂ)))) *
            aut (Matrix.diagonal (fun i => ((fd (hH.eigenvalues i) : ℝ) : ℂ))) :=
            congrArg₂ (· * ·) (congrArg₂ (· - ·) hH_eq hμ1_eq) hΓ_eq
      _ = aut (Matrix.diagonal (fun i =>
            ((((hH.eigenvalues i - μ) * fd (hH.eigenvalues i) : ℝ)) : ℂ))) := by
            rw [← map_sub, ← map_mul, Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal]
            congr 2
            ext i
            push_cast
            ring
  have hop_eq :
      opBinEnt Γ =
        aut (Matrix.diagonal (fun i => ((binEnt (fd (hH.eigenvalues i)) : ℝ) : ℂ))) := by
    dsimp only [opBinEnt, Γ]
    rw [← cfc_comp binEnt fd H hH.isSelfAdjoint
      continuous_binEnt.continuousOn hcont_fd.continuousOn]
    simpa [Matrix.IsHermitian.cfc, u, aut, Function.comp_def] using hH.cfc_eq (binEnt ∘ fd)
  have hfz_eq :
      cfc fz H = aut (Matrix.diagonal (fun i => ((fz (hH.eigenvalues i) : ℝ) : ℂ))) := by
    simpa [Matrix.IsHermitian.cfc, u, aut, Function.comp_def] using hH.cfc_eq fz
  have htr1 :
      (((H - (μ : ℂ) • (1 : Matrix ι ι ℂ)) * Γ).trace).re =
        ∑ i : ι, (hH.eigenvalues i - μ) * fd (hH.eigenvalues i) := by
    rw [hprod_eq, htrace_aut, Matrix.trace_diagonal, Complex.re_sum]
    simp
  have htr2 : trBinEnt Γ = ∑ i : ι, binEnt (fd (hH.eigenvalues i)) := by
    dsimp only [trBinEnt]
    rw [hop_eq, htrace_aut, Matrix.trace_diagonal, Complex.re_sum]
    simp
  have htr3 : ((cfc fz H).trace).re = ∑ i : ι, fz (hH.eigenvalues i) := by
    rw [hfz_eq, htrace_aut, Matrix.trace_diagonal, Complex.re_sum]
    simp
  rw [htr1, htr2, htr3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa [fd, fz, neg_mul] using scalar_fermiDirac_identity (hH.eigenvalues i) μ T hT

private lemma torusAdj_symm {d L : ℕ} (x y : Torus d L) : torusAdj x y ↔ torusAdj y x := by
  constructor <;> rintro ⟨j, h1, h2⟩ <;> exact ⟨j, fun i hi => (h1 i hi).symm, h2.symm⟩

private lemma isHermitian_hopping_add_proj {d L : ℕ} (u : ℝ) (W : Finset (Torus d L)) :
    (hoppingMatrix d L + (u : ℂ) • projMatrix W).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    hoppingMatrix, projMatrix, Matrix.diagonal_apply, star_add, star_mul',
    Complex.star_def, Complex.conj_ofReal]
  simp only [torusAdj_symm y x]
  by_cases hxy : y = x
  · subst hxy
    by_cases hadj : torusAdj y y <;> by_cases hw : y ∈ W <;> simp [hadj, hw]
  · have hxy' : x ≠ y := Ne.symm hxy
    by_cases hadj : torusAdj x y <;> simp [hadj, hxy, hxy']

private lemma isHermitian_restrictedHopping {d L : ℕ} (W : Finset (Torus d L)) :
    (restrictedHopping d L W).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, restrictedHopping, hoppingMatrix]
  simp only [torusAdj_symm y.1 x.1]
  by_cases hadj : torusAdj x.1 y.1 <;> simp [hadj]

private lemma exists_fermiDirac_dm_infinite {d L : ℕ} [NeZero L] (T : ℝ) (hT : 0 < T)
    (μ : ℝ) (W : Finset (Torus d L)) :
    ∃ Γ : Matrix (Torus d L) (Torus d L) ℂ,
      AdmissibleDM .infinite W Γ ∧
      elecEnergy .infinite μ W Γ - T * trBinEnt Γ = -T * fermionLogZ d L .infinite T μ W := by
  let Ω := {x : Torus d L // x ∉ W}
  let HΩ := restrictedHopping d L W
  have hHΩ : HΩ.IsHermitian := isHermitian_restrictedHopping W
  let ΓΩ : Matrix Ω Ω ℂ := cfc (fun e : ℝ => (1 + Real.exp ((e - μ) / T))⁻¹) HΩ
  obtain ⟨⟨hΓΩ_psd, h1mΓΩ_psd⟩, hidΩ⟩ := hermitian_fermiDirac_identity HΩ hHΩ T hT μ
  let ι : Matrix (Torus d L) Ω ℂ := Matrix.of fun x y => if x = y.1 then 1 else 0
  have hι_apply : ∀ (x : Torus d L) (y : Ω), ι x y = if x = y.1 then 1 else 0 :=
    fun _ _ => rfl
  have hιH_apply : ∀ (y : Ω) (x : Torus d L), ιᴴ y x = if x = y.1 then 1 else 0 := by
    intro y x
    rw [Matrix.conjTranspose_apply, hι_apply]
    by_cases h : x = y.1 <;> simp [h]
  have hι_comp : ιᴴ * ι = (1 : Matrix Ω Ω ℂ) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [hιH_apply, hι_apply]
    by_cases hab : a = b
    · subst hab
      have hsum :
          (∑ x : Torus d L, (if x = a.1 then (1 : ℂ) else 0) * (if x = a.1 then 1 else 0)) =
            ∑ x : Torus d L, if x = a.1 then (1 : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x = a.1 <;> simp [hx]
      rw [hsum]
      simp
    · rw [if_neg hab]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : x = a.1
      · subst hx
        have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
        simp [hne]
      · simp [hx]
  have hι_proj : ι * ιᴴ + projMatrix W = (1 : Matrix (Torus d L) (Torus d L) ℂ) := by
    ext x y
    rw [Matrix.add_apply, Matrix.mul_apply, projMatrix, Matrix.diagonal_apply, Matrix.one_apply]
    simp only [hι_apply, hιH_apply]
    by_cases hxy : x = y
    · subst hxy
      by_cases hx : x ∉ W
      · have : (∑ a : Ω, (if x = a.1 then (1 : ℂ) else 0) * (if x = a.1 then 1 else 0)) =
            ∑ a : Ω, if a = ⟨x, hx⟩ then (1 : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : a = ⟨x, hx⟩
          · subst ha; simp
          · have hne : x ≠ a.1 := fun h => ha (Subtype.ext h.symm)
            simp [hne, ha]
        rw [this]
        have hmem : x ∈ W ↔ False := ⟨hx, False.elim⟩
        simp [hmem]
      · push_neg at hx
        have : (∑ a : Ω, (if x = a.1 then (1 : ℂ) else 0) * (if x = a.1 then 1 else 0)) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          have hne : x ≠ a.1 := fun h => a.2 (h ▸ hx)
          simp [hne]
        rw [this]
        simp [hx]
    · have : (∑ a : Ω, (if x = a.1 then (1 : ℂ) else 0) * (if y = a.1 then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases hxa : x = a.1
        · subst hxa
          have hne : y ≠ a.1 := Ne.symm hxy
          simp [hne]
        · simp [hxa]
      rw [this]
      simp [hxy]
  let extHom : Matrix Ω Ω ℂ →⋆ₙₐ[ℝ] Matrix (Torus d L) (Torus d L) ℂ :=
    { toFun := fun M => ι * M * ιᴴ
      map_smul' := fun r M => by simp [Matrix.smul_mul, Matrix.mul_smul]
      map_zero' := by simp
      map_add' := fun M N => by simp [Matrix.mul_add, Matrix.add_mul]
      map_mul' := fun M N => by
        calc
          ι * (M * N) * ιᴴ = ι * M * (1 : Matrix Ω Ω ℂ) * N * ιᴴ := by simp [Matrix.mul_assoc]
          _ = (ι * M * ιᴴ) * (ι * N * ιᴴ) := by rw [← hι_comp]; simp [Matrix.mul_assoc]
      map_star' := fun M => by
        simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc] }
  have hext_apply : ∀ M : Matrix Ω Ω ℂ, extHom M = ι * M * ιᴴ := fun _ => rfl
  have hext_fn :
      (extHom : Matrix Ω Ω ℂ → Matrix (Torus d L) (Torus d L) ℂ) = fun M => ι * M * ιᴴ := rfl
  have hext_cont : Continuous extHom := by
    rw [hext_fn]
    have h1 : Continuous (fun M : Matrix Ω Ω ℂ => ι * M) :=
      Continuous.matrix_mul continuous_const continuous_id
    exact Continuous.matrix_mul h1 continuous_const
  let Γ : Matrix (Torus d L) (Torus d L) ℂ := ι * ΓΩ * ιᴴ
  have hΓ_psd : Γ.PosSemidef := hΓΩ_psd.mul_mul_conjTranspose_same ι
  have h1mΓ_psd : ((1 : Matrix (Torus d L) (Torus d L) ℂ) - Γ).PosSemidef := by
    have hdecomp :
        (1 : Matrix (Torus d L) (Torus d L) ℂ) - Γ =
          ι * ((1 : Matrix Ω Ω ℂ) - ΓΩ) * ιᴴ + projMatrix W := by
      dsimp only [Γ]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      calc
        (1 : Matrix (Torus d L) (Torus d L) ℂ) - ι * ΓΩ * ιᴴ
          = (ι * ιᴴ + projMatrix W) - ι * ΓΩ * ιᴴ := by rw [hι_proj]
        _ = (ι * ιᴴ - ι * ΓΩ * ιᴴ) + projMatrix W := by abel
    rw [hdecomp]
    have hproj_psd : (projMatrix W).PosSemidef := by
      refine Matrix.PosSemidef.diagonal fun x => ?_
      by_cases hx : x ∈ W <;> simp [hx]
    exact (h1mΓΩ_psd.mul_mul_conjTranspose_same ι).add hproj_psd
  have hΓ_supp : ∀ x ∈ W, ∀ y : Torus d L, Γ x y = 0 := by
    intro x hx y
    dsimp only [Γ]
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Matrix.mul_apply]
    have : (∑ b : Ω, ι x b * ΓΩ b a) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      have hne : x ≠ b.1 := fun h => b.2 (h ▸ hx)
      simp [hι_apply, hne]
    rw [this, zero_mul]
  refine ⟨Γ, ⟨⟨hΓ_psd, h1mΓ_psd⟩, fun _ => hΓ_supp⟩, ?_⟩
  have helec_eq :
      elecEnergy .infinite μ W Γ =
        (((HΩ - (μ : ℂ) • (1 : Matrix Ω Ω ℂ)) * ΓΩ).trace).re := by
    dsimp only [elecEnergy, Γ]
    rw [add_zero]
    apply congrArg Complex.re
    have hcomp_H :
        ιᴴ * ((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) * ι) =
          HΩ - (μ : ℂ) • (1 : Matrix Ω Ω ℂ) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        hι_comp]
      congr 1
      ext a b
      rw [Matrix.mul_apply]
      have hinner :
          ∀ x : Torus d L, (hoppingMatrix d L * ι) x b = hoppingMatrix d L x b.1 := by
        intro x
        rw [Matrix.mul_apply]
        have : (∑ y : Torus d L, hoppingMatrix d L x y * ι y b) =
            ∑ y : Torus d L, if y = b.1 then hoppingMatrix d L x b.1 else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hι_apply]
          by_cases hy : y = b.1
          · subst hy; simp
          · simp [hy]
        rw [this]
        simp
      have houter :
          (∑ x : Torus d L, ιᴴ a x * (hoppingMatrix d L * ι) x b) =
            ∑ x : Torus d L, if x = a.1 then hoppingMatrix d L a.1 b.1 else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hιH_apply, hinner]
        by_cases hx : x = a.1
        · subst hx; simp
        · simp [hx]
      rw [houter]
      simp [HΩ, restrictedHopping]
    calc
      ((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) *
          (ι * ΓΩ * ιᴴ)).trace
        = (((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) *
            (ι * ΓΩ)) * ιᴴ).trace := by
            rw [← Matrix.mul_assoc _ (ι * ΓΩ) ιᴴ]
      _ = (ιᴴ * (hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) *
            (ι * ΓΩ)).trace :=
            Matrix.trace_mul_cycle _ (ι * ΓΩ) ιᴴ
      _ = ((ιᴴ *
            ((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) * ι)) *
            ΓΩ).trace := by
            congr 1
            simp only [Matrix.mul_assoc]
      _ = ((HΩ - (μ : ℂ) • (1 : Matrix Ω Ω ℂ)) * ΓΩ).trace := by
            rw [hcomp_H]
  have hop_eq : trBinEnt Γ = trBinEnt ΓΩ := by
    dsimp only [trBinEnt, opBinEnt]
    have h1 : cfc binEnt Γ = extHom (cfc binEnt ΓΩ) := by
      have hφa : IsSelfAdjoint (extHom ΓΩ) := by
        rw [hext_apply]
        exact hΓ_psd.isHermitian.isSelfAdjoint
      rw [← cfcₙ_eq_cfc (R := ℝ) (f := binEnt) (a := Γ) continuous_binEnt.continuousOn binEnt_zero,
        ← cfcₙ_eq_cfc (R := ℝ) (f := binEnt) (a := ΓΩ) continuous_binEnt.continuousOn binEnt_zero]
      have hmap := (NonUnitalStarAlgHom.map_cfcₙ (R := ℝ) extHom binEnt ΓΩ
        continuous_binEnt.continuousOn binEnt_zero hext_cont
        hΓΩ_psd.isHermitian.isSelfAdjoint hφa).symm
      rwa [hext_apply] at hmap
    rw [h1, hext_apply, Matrix.trace_mul_cycle, hι_comp, Matrix.one_mul]
  rw [helec_eq, hop_eq]
  simpa [fermionLogZ, HΩ, ΓΩ] using hidΩ

private lemma exists_fermiDirac_dm {d L : ℕ} [NeZero L] (U : Repulsion) (T : ℝ) (hT : 0 < T)
    (μ : ℝ) (W : Finset (Torus d L)) :
    ∃ Γ : Matrix (Torus d L) (Torus d L) ℂ,
      AdmissibleDM U W Γ ∧
      elecEnergy U μ W Γ - T * trBinEnt Γ = -T * fermionLogZ d L U T μ W := by
  cases U with
  | finite u =>
      let H := hoppingMatrix d L + (u : ℂ) • projMatrix W
      have hH : H.IsHermitian := isHermitian_hopping_add_proj u W
      let Γ := cfc (fun e : ℝ => (1 + Real.exp ((e - μ) / T))⁻¹) H
      obtain ⟨hDM, hid⟩ := hermitian_fermiDirac_identity H hH T hT μ
      refine ⟨Γ, ⟨hDM, fun h => by cases h⟩, ?_⟩
      have helec : elecEnergy (.finite u) μ W Γ =
          (((H - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) * Γ).trace).re := by
        have hsplit :
            (H - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) * Γ =
              (hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) * Γ +
                ((u : ℂ) • projMatrix W) * Γ := by
          dsimp only [H]
          rw [add_sub_right_comm, Matrix.add_mul]
        rw [hsplit, Matrix.trace_add, Complex.add_re]
        dsimp only [elecEnergy]
        congr 1
        have hproj_tr :
            (((u : ℂ) • projMatrix W) * Γ).trace = (u : ℂ) * ∑ x ∈ W, Γ x x := by
          simp only [Matrix.trace, Matrix.diag_apply]
          calc
            (∑ x : Torus d L, (((u : ℂ) • projMatrix W) * Γ) x x)
              = ∑ x : Torus d L, if x ∈ W then (u : ℂ) * Γ x x else 0 := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [Matrix.mul_apply]
                  simp [projMatrix, Matrix.diagonal_apply]
            _ = ∑ x ∈ W, (u : ℂ) * Γ x x := by
                  rw [← Finset.sum_filter]
                  congr 1
                  ext x
                  simp
            _ = (u : ℂ) * ∑ x ∈ W, Γ x x := (Finset.mul_sum _ _ _).symm
        rw [hproj_tr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.re_sum]
      rw [helec]
      simpa [fermionLogZ, H, Γ] using hid
  | infinite =>
      exact exists_fermiDirac_dm_infinite T hT μ W

private noncomputable def reindexStarAlgHom {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) : Matrix m m ℂ →⋆ₐ[ℝ] Matrix n n ℂ where
  __ := (Matrix.reindexAlgEquiv ℝ ℂ e).toAlgHom
  map_star' _ := Matrix.ext fun _ _ => rfl

private lemma reindexStarAlgHom_apply {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (M : Matrix m m ℂ) (x y : n) :
    reindexStarAlgHom e M x y = M (e.symm x) (e.symm y) :=
  rfl

private lemma fermionLogZ_translate {d L : ℕ} [NeZero L] (U : Repulsion) (T μ : ℝ)
    (hT : 0 < T) (W : Finset (Torus d L)) (t : Torus d L) :
    fermionLogZ d L U T μ (W.image (· + t)) = fermionLogZ d L U T μ W := by
  let fz : ℝ → ℝ := fun e => Real.log (1 + Real.exp (-(e - μ) / T))
  have hcont_fz : Continuous fz := by
    refine Continuous.log ?_ fun e => by positivity
    exact continuous_const.add
      (Real.continuous_exp.comp ((continuous_id.sub continuous_const).neg.div_const T))
  have hadj_shift : ∀ x y : Torus d L, torusAdj (x - t) (y - t) ↔ torusAdj x y := by
    intro x y
    refine ⟨?_, ?_⟩
    · rintro ⟨j, h1, h2⟩
      refine ⟨j, fun i hi => ?_, ?_⟩
      · have hxi : x i - t i = y i - t i := h1 i hi
        calc
          x i = (x i - t i) + t i := by abel
          _ = (y i - t i) + t i := by rw [hxi]
          _ = y i := by abel
      · rcases h2 with h | h
        · refine Or.inl ?_
          change y j - t j = x j - t j + 1 at h
          calc
            y j = (y j - t j) + t j := by abel
            _ = ((x j - t j) + 1) + t j := by rw [h]
            _ = x j + 1 := by abel
        · refine Or.inr ?_
          change x j - t j = y j - t j + 1 at h
          calc
            x j = (x j - t j) + t j := by abel
            _ = ((y j - t j) + 1) + t j := by rw [h]
            _ = y j + 1 := by abel
    · rintro ⟨j, h1, h2⟩
      refine ⟨j, fun i hi => by simp [h1 i hi], ?_⟩
      rcases h2 with h | h
      · refine Or.inl ?_
        change y j - t j = (x j - t j) + 1
        rw [h]
        abel
      · refine Or.inr ?_
        change x j - t j = (y j - t j) + 1
        rw [h]
        abel
  have hmem_shift : ∀ x : Torus d L, x ∈ W.image (· + t) ↔ x - t ∈ W := by
    intro x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
    · intro hx
      exact ⟨x - t, hx, by abel⟩
  have htrace_reindex :
      ∀ {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
        (e : ι₁ ≃ ι₂) (M : Matrix ι₁ ι₁ ℂ), (M.IsHermitian) →
        ((cfc fz (reindexStarAlgHom e M)).trace).re = ((cfc fz M).trace).re := by
    intro ι₁ ι₂ _ _ _ _ e M hM
    let φ := reindexStarAlgHom e
    have hcont_φ : Continuous φ :=
      continuous_matrix fun x y => continuous_id.matrix_elem (e.symm x) (e.symm y)
    have hφM_sa : IsSelfAdjoint (φ M) := by
      rw [IsSelfAdjoint, ← map_star, hM.isSelfAdjoint.star_eq]
    have hmap := StarAlgHom.map_cfc (R := ℝ) φ fz M
      hcont_fz.continuousOn hcont_φ hM.isSelfAdjoint hφM_sa
    rw [← hmap]
    apply congrArg Complex.re
    simp only [Matrix.trace, Matrix.diag_apply, φ, reindexStarAlgHom_apply]
    exact e.symm.sum_comp (fun z => cfc fz M z z)
  cases U with
  | finite u =>
      let e : Torus d L ≃ Torus d L := Equiv.addRight t
      let H := hoppingMatrix d L + (u : ℂ) • projMatrix W
      have hH : H.IsHermitian := isHermitian_hopping_add_proj u W
      have hHeq :
          reindexStarAlgHom e H =
            hoppingMatrix d L + (u : ℂ) • projMatrix (W.image (· + t)) := by
        ext x y
        rw [reindexStarAlgHom_apply]
        dsimp only [H, e]
        simp only [Equiv.addRight_symm, Equiv.coe_addRight, Matrix.add_apply, Matrix.smul_apply,
          hoppingMatrix, projMatrix, Matrix.diagonal_apply]
        have hadj : torusAdj (x + -t) (y + -t) ↔ torusAdj x y := by
          simpa [sub_eq_add_neg] using hadj_shift x y
        have heq_xy : x + -t = y + -t ↔ x = y := (add_left_injective (-t)).eq_iff
        have hmem_x : x + -t ∈ W ↔ x ∈ W.image (· + t) := by
          simpa [sub_eq_add_neg] using (hmem_shift x).symm
        simp only [hadj, heq_xy, hmem_x]
      dsimp only [fermionLogZ]
      rw [← hHeq]
      exact htrace_reindex e H hH
  | infinite =>
      let e : {x : Torus d L // x ∉ W} ≃ {x : Torus d L // x ∉ W.image (· + t)} :=
        { toFun := fun x => ⟨x.1 + t, by rw [hmem_shift]; simpa using x.2⟩
          invFun := fun y => ⟨y.1 - t, fun h => y.2 ((hmem_shift y.1).mpr h)⟩
          left_inv := fun x => Subtype.ext (add_sub_cancel_right x.1 t)
          right_inv := fun y => Subtype.ext (sub_add_cancel y.1 t) }
      let H := restrictedHopping d L W
      have hH : H.IsHermitian := isHermitian_restrictedHopping W
      have hHeq : reindexStarAlgHom e H = restrictedHopping d L (W.image (· + t)) := by
        ext x y
        rw [reindexStarAlgHom_apply]
        change (if torusAdj (x.1 - t) (y.1 - t) then (-1 : ℂ) else 0) =
          if torusAdj x.1 y.1 then (-1 : ℂ) else 0
        simp only [hadj_shift x.1 y.1]
      dsimp only [fermionLogZ]
      rw [← hHeq]
      exact htrace_reindex e H hH

private lemma tendsto_floor_mul_div (d : ℕ) (hd : 2 ≤ d) (n : ℝ) (hn0 : 0 ≤ n) :
    Filter.Tendsto
      (fun L : ℕ => ((Nat.floor (n * ((L ^ d : ℕ) : ℝ)) : ℕ) : ℝ) / ((L ^ d : ℕ) : ℝ))
      Filter.atTop (nhds n) := by
  have hlo : Filter.Tendsto (fun L : ℕ => n - 1 / (L : ℝ)) Filter.atTop (nhds n) := by
    simpa using (tendsto_const_nhds (x := n)).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with L hL1
    let N : ℝ := ((L ^ d : ℕ) : ℝ)
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
    have hL_le_N : (L : ℝ) ≤ N := by
      have h1 : L ^ 1 ≤ L ^ d := Nat.pow_le_pow_right hL1 (by omega)
      simpa [N] using (Nat.cast_le (α := ℝ)).mpr h1
    have hN_pos : 0 < N := lt_of_lt_of_le hL_pos hL_le_N
    have hlt : n * N - 1 ≤ (Nat.floor (n * N) : ℝ) := by
      have h := Nat.lt_floor_add_one (n * N)
      linarith
    have hdiv : n - 1 / N ≤ (Nat.floor (n * N) : ℝ) / N := by
      have := div_le_div_of_nonneg_right hlt hN_pos.le
      rwa [sub_div, mul_div_cancel_right₀ n hN_pos.ne'] at this
    have hinv : 1 / N ≤ 1 / (L : ℝ) := one_div_le_one_div_of_le hL_pos hL_le_N
    dsimp only [N] at hdiv hinv
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with L hL1
    let N : ℝ := ((L ^ d : ℕ) : ℝ)
    have hN_pos : 0 < N := Nat.cast_pos.mpr (pow_pos hL1 d)
    have hle : (Nat.floor (n * N) : ℝ) ≤ n * N := Nat.floor_le (mul_nonneg hn0 hN_pos.le)
    exact (div_le_iff₀ hN_pos).mpr hle

private lemma canonical_sub_le_pressure {d : ℕ} (hd : 2 ≤ d) {U : Repulsion} {T : ℝ} (hT : 0 < T)
    (sys : InfiniteSystemInput d U T hT) (μ μh n : ℝ) (hn : n ∈ Set.Ioo (0 : ℝ) 1) :
    μh * n - canonicalFreeEnergy d U T μ n ≤ pressure d U T μ μh := by
  have hlhs :
      Filter.Tendsto
        (fun L : ℕ =>
          μh * (((Nat.floor (n * ((L ^ d : ℕ) : ℝ)) : ℕ) : ℝ) / ((L ^ d : ℕ) : ℝ)) -
            canonicalFreeEnergyNat d L U T μ n)
        Filter.atTop (nhds (μh * n - canonicalFreeEnergy d U T μ n)) :=
    (tendsto_const_nhds.mul (tendsto_floor_mul_div d hd n hn.1.le)).sub
      (sys.canonical_tendsto μ n hn)
  refine le_of_tendsto_of_tendsto hlhs (sys.pressure_tendsto μ μh) ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with L hL
  letI : NeZero L := neZeroOfThreeLe hL
  let N : ℝ := ((L ^ d : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (pow_pos (by omega) d)
  let kL : ℕ := Nat.floor (n * N)
  have hkL_le : kL ≤ (Finset.univ : Finset (Torus d L)).card := by
    have h1 : kL ≤ L ^ d :=
      Nat.floor_le_of_le (mul_le_of_le_one_left hN_pos.le hn.2.le)
    have h2 : (Finset.univ : Finset (Torus d L)).card = L ^ d := by simp [Torus]
    exact h2.symm ▸ h1
  obtain ⟨W₀, _, hW₀_card⟩ := Finset.exists_subset_card_eq hkL_le
  let SL := Finset.univ.filter fun W : Finset (Torus d L) => W.card = kL
  have hSL_ne : SL.Nonempty := ⟨W₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW₀_card⟩⟩
  let ZL : ℝ := ∑ W ∈ SL, Real.exp (fermionLogZ d L U T μ W)
  have hZL_pos : 0 < ZL := Finset.sum_pos (fun _ _ => Real.exp_pos _) hSL_ne
  have hsum_le :
      Real.exp (μh * (kL : ℝ) / T) * ZL ≤
        ∑ W : Finset (Torus d L), Real.exp (μh * (W.card : ℝ) / T + fermionLogZ d L U T μ W) := by
    calc
      Real.exp (μh * (kL : ℝ) / T) * ZL
        = ∑ W ∈ SL, Real.exp (μh * (W.card : ℝ) / T + fermionLogZ d L U T μ W) := by
            dsimp only [ZL]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun W hW => ?_
            rw [(Finset.mem_filter.mp hW).2, Real.exp_add]
      _ ≤ ∑ W : Finset (Torus d L),
            Real.exp (μh * (W.card : ℝ) / T + fermionLogZ d L U T μ W) := by
            dsimp only [SL]
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun W _ => ?_
            split_ifs
            · exact le_rfl
            · exact (Real.exp_pos _).le
  have hlog_le :
      μh * (kL : ℝ) / T + Real.log ZL ≤
        Real.log (∑ W : Finset (Torus d L),
          Real.exp (μh * (W.card : ℝ) / T + fermionLogZ d L U T μ W)) := by
    have hpos : 0 < Real.exp (μh * (kL : ℝ) / T) * ZL :=
      mul_pos (Real.exp_pos _) hZL_pos
    have h := Real.log_le_log hpos hsum_le
    rwa [Real.log_mul (Real.exp_pos _).ne' hZL_pos.ne', Real.log_exp] at h
  have hmul := mul_le_mul_of_nonneg_left hlog_le (div_nonneg hT.le hN_pos.le)
  have hlhs_eq :
      (T / N) * (μh * (kL : ℝ) / T + Real.log ZL) =
        μh * ((kL : ℝ) / N) - canonicalFreeEnergyL d L U T μ n := by
    dsimp only [canonicalFreeEnergyL, ZL, SL, kL, N]
    have hTne : T ≠ 0 := hT.ne'
    have hNne : ((L ^ d : ℕ) : ℝ) ≠ 0 := by dsimp only [N] at hN_pos; exact hN_pos.ne'
    field_simp <;> ring
  rw [hlhs_eq] at hmul
  rw [canonicalFreeEnergyNat, dif_pos hL, finitePressureNat, dif_pos hL]
  exact hmul

private lemma canonicalFreeEnergy_eq_affine {d : ℕ} (hd : 2 ≤ d) {U : Repulsion} {T : ℝ}
    (hT : 0 < T) (sys : InfiniteSystemInput d U T hT) (μ ν μh_star nh : ℝ)
    (hν0 : 0 < ν) (hnh : nh ∈ Set.Icc ν (1 - ν)) (hν_le : ν ≤ 1 / 4)
    (htrans : IsTransitionPoint d U T μ (ν / 2) μh_star) :
    canonicalFreeEnergy d U T μ nh = μh_star * nh - pressure d U T μ μh_star := by
  have hnh_Ioo : nh ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hnh.1], by linarith [hnh.2]⟩
  obtain ⟨μh₀, hsub⟩ := convexOn_Ioo_exists_subgrad (sys.canonical_convex μ) hnh_Ioo
  have hP0_le : pressure d U T μ μh₀ ≤ μh₀ * nh - canonicalFreeEnergy d U T μ nh := by
    rw [sys.canonical_duality μ μh₀]
    refine csSup_le ⟨μh₀ * nh - canonicalFreeEnergy d U T μ nh, nh, hnh_Ioo, rfl⟩ ?_
    rintro v ⟨n, hn, rfl⟩
    have h := hsub n hn
    rw [mul_sub] at h
    linarith
  have hP0_ge := canonical_sub_le_pressure hd hT sys μ μh₀ nh hnh_Ioo
  have hP0_eq : pressure d U T μ μh₀ = μh₀ * nh - canonicalFreeEnergy d U T μ nh :=
    le_antisymm hP0_le hP0_ge
  have hnh_subgrad :
      ∀ μh' : ℝ, pressure d U T μ μh₀ + nh * (μh' - μh₀) ≤ pressure d U T μ μh' := by
    intro μh'
    have h := canonical_sub_le_pressure hd hT sys μ μh' nh hnh_Ioo
    have hring : nh * (μh' - μh₀) = μh' * nh - μh₀ * nh := by ring
    rw [hring]
    linarith [hP0_eq, h]
  have hμh_eq : μh₀ = μh_star := by
    rcases lt_trichotomy μh₀ μh_star with hlt | heq | hgt
    · have hle := htrans.2.2.1 μh₀ hlt nh hnh_subgrad
      linarith [hnh.1]
    · exact heq
    · have hge := htrans.2.2.2 μh₀ hgt nh hnh_subgrad
      linarith [hnh.2]
  subst hμh_eq
  linarith [hP0_eq]

private noncomputable def canonicalState (d L : ℕ) [NeZero L]
    (U : Repulsion) (T : ℝ) (hT : 0 < T) (μ nh : ℝ) (hnh : nh ∈ Set.Ioo (0 : ℝ) 1) :
    State d L U :=
  let N : ℝ := ((L ^ d : ℕ) : ℝ)
  let kL : ℕ := Nat.floor (nh * N)
  let SL : Finset (Finset (Torus d L)) :=
    Finset.univ.filter fun W : Finset (Torus d L) => W.card = kL
  let ZL : ℝ := ∑ W ∈ SL, Real.exp (fermionLogZ d L U T μ W)
  have hSL_ne : SL.Nonempty := by
    have hL_pos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    have hN_pos : 0 < N := Nat.cast_pos.mpr (pow_pos hL_pos d)
    have hkL_le : kL ≤ (Finset.univ : Finset (Torus d L)).card := by
      have h1 : kL ≤ L ^ d :=
        Nat.floor_le_of_le (mul_le_of_le_one_left hN_pos.le hnh.2.le)
      have h2 : (Finset.univ : Finset (Torus d L)).card = L ^ d := by simp [Torus]
      exact h2.symm ▸ h1
    obtain ⟨W₀, _, hW₀⟩ := Finset.exists_subset_card_eq hkL_le
    exact ⟨W₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW₀⟩⟩
  have hZL_pos : 0 < ZL := Finset.sum_pos (fun _ _ => Real.exp_pos _) hSL_ne
  { heavyLaw := fun W => if W ∈ SL then Real.exp (fermionLogZ d L U T μ W) / ZL else 0
    heavyLaw_nonneg := fun W => by
      split_ifs
      · exact div_nonneg (Real.exp_pos _).le hZL_pos.le
      · exact le_rfl
    heavyLaw_sum := by
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (· ∈ SL) = SL := by ext W; simp
      rw [hfilt, ← Finset.sum_div]
      exact div_self hZL_pos.ne'
    dm := fun W => Classical.choose (exists_fermiDirac_dm U T hT μ W)
    dm_admissible := fun W => (Classical.choose_spec (exists_fermiDirac_dm U T hT μ W)).1 }

private lemma canonicalState_heavyLaw_translate {d L : ℕ} [NeZero L]
    (U : Repulsion) (T : ℝ) (hT : 0 < T) (μ nh : ℝ) (hnh : nh ∈ Set.Ioo (0 : ℝ) 1)
    (t : Torus d L) (W : Finset (Torus d L)) :
    (canonicalState d L U T hT μ nh hnh).heavyLaw (W.image (· + t)) =
      (canonicalState d L U T hT μ nh hnh).heavyLaw W := by
  dsimp only [canonicalState]
  have hcard : (W.image (· + t)).card = W.card :=
    Finset.card_image_of_injective W (add_left_injective t)
  rw [fermionLogZ_translate U T μ hT W t]
  have hmem :
      (W.image (· + t) ∈ Finset.univ.filter fun W' : Finset (Torus d L) =>
          W'.card = Nat.floor (nh * ((L ^ d : ℕ) : ℝ))) ↔
        (W ∈ Finset.univ.filter fun W' : Finset (Torus d L) =>
          W'.card = Nat.floor (nh * ((L ^ d : ℕ) : ℝ))) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcard]
  simp only [hmem]

private lemma canonicalState_freeEnergy_eq {d L : ℕ} [NeZero L]
    (U : Repulsion) (T : ℝ) (hT : 0 < T) (μ μh nh : ℝ) (hnh : nh ∈ Set.Ioo (0 : ℝ) 1) :
    freeEnergyFunc d L U T μ μh (canonicalState d L U T hT μ nh hnh) / ((L ^ d : ℕ) : ℝ) =
      -μh * (((Nat.floor (nh * ((L ^ d : ℕ) : ℝ)) : ℕ) : ℝ) / ((L ^ d : ℕ) : ℝ)) +
        canonicalFreeEnergyL d L U T μ nh := by
  let N : ℝ := ((L ^ d : ℕ) : ℝ)
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (pow_pos hL_pos d)
  let kL : ℕ := Nat.floor (nh * N)
  let SL : Finset (Finset (Torus d L)) :=
    Finset.univ.filter fun W : Finset (Torus d L) => W.card = kL
  let ZL : ℝ := ∑ W ∈ SL, Real.exp (fermionLogZ d L U T μ W)
  have hSL_ne : SL.Nonempty := by
    have hkL_le : kL ≤ (Finset.univ : Finset (Torus d L)).card := by
      have h1 : kL ≤ L ^ d :=
        Nat.floor_le_of_le (mul_le_of_le_one_left hN_pos.le hnh.2.le)
      have h2 : (Finset.univ : Finset (Torus d L)).card = L ^ d := by simp [Torus]
      exact h2.symm ▸ h1
    obtain ⟨W₀, _, hW₀⟩ := Finset.exists_subset_card_eq hkL_le
    exact ⟨W₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW₀⟩⟩
  have hZL_pos : 0 < ZL := Finset.sum_pos (fun _ _ => Real.exp_pos _) hSL_ne
  let f := canonicalState d L U T hT μ nh hnh
  have hdm_eq :
      ∀ W : Finset (Torus d L),
        elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) = -T * fermionLogZ d L U T μ W :=
    fun W => (Classical.choose_spec (exists_fermiDirac_dm U T hT μ W)).2
  have hFE : freeEnergyFunc d L U T μ μh f = -μh * (kL : ℝ) - T * Real.log ZL := by
    dsimp only [freeEnergyFunc, shannonEnt]
    rw [mul_neg, sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hsum :
        (∑ W : Finset (Torus d L),
          (f.heavyLaw W *
              (elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) - μh * (W.card : ℝ)) +
            T * (f.heavyLaw W * Real.log (f.heavyLaw W)))) =
        ∑ W : Finset (Torus d L), f.heavyLaw W * (-μh * (kL : ℝ) - T * Real.log ZL) := by
      refine Finset.sum_congr rfl fun W _ => ?_
      rw [hdm_eq W]
      have hfW : f.heavyLaw W =
          if W ∈ SL then Real.exp (fermionLogZ d L U T μ W) / ZL else 0 := rfl
      by_cases hW : W ∈ SL
      · have hcard : W.card = kL := (Finset.mem_filter.mp hW).2
        have hlaw : f.heavyLaw W = Real.exp (fermionLogZ d L U T μ W) / ZL := by
          rw [hfW, if_pos hW]
        have hlog : Real.log (f.heavyLaw W) = fermionLogZ d L U T μ W - Real.log ZL := by
          rw [hlaw, Real.log_div (Real.exp_pos _).ne' hZL_pos.ne', Real.log_exp]
        rw [hlog, hcard]
        ring
      · have hlaw : f.heavyLaw W = 0 := by rw [hfW, if_neg hW]
        simp [hlaw]
    rw [hsum, ← Finset.sum_mul, f.heavyLaw_sum, one_mul]
  rw [hFE]
  dsimp only [canonicalFreeEnergyL, ZL, SL, kL, N]
  have hNne : ((L ^ d : ℕ) : ℝ) ≠ 0 := by dsimp only [N] at hN_pos; exact hN_pos.ne'
  field_simp <;> ring

private lemma translation_inv_site_marginal {d L : ℕ} [NeZero L] {U : Repulsion}
    (f : State d L U)
    (hInv : ∀ (t : Torus d L) (W : Finset (Torus d L)),
      f.heavyLaw (W.image (· + t)) = f.heavyLaw W)
    (z : Torus d L) :
    (∑ W : Finset (Torus d L), if z ∈ W then f.heavyLaw W else 0) = heavyDensityFinite f := by
  let g (u : Torus d L) : ℝ := ∑ W : Finset (Torus d L), if u ∈ W then f.heavyLaw W else 0
  have hg_const : ∀ u : Torus d L, g u = g z := by
    intro u
    let t : Torus d L := u - z
    let et : Finset (Torus d L) ≃ Finset (Torus d L) :=
      { toFun := fun W => W.image (· + t)
        invFun := fun W => W.image (· - t)
        left_inv := fun W => by
          ext a
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩
            simpa using hc
          · intro ha
            exact ⟨a + t, ⟨a, ha, rfl⟩, by abel⟩
        right_inv := fun W => by
          ext a
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩
            simpa using hc
          · intro ha
            exact ⟨a - t, ⟨a, ha, rfl⟩, by abel⟩ }
    have het : ∀ W : Finset (Torus d L), et W = W.image (· + t) := fun _ => rfl
    have hmem : ∀ W : Finset (Torus d L), u ∈ et W ↔ z ∈ W := by
      intro W
      rw [het W, Finset.mem_image]
      constructor
      · rintro ⟨a, ha, heq⟩
        have h : a = z := by
          calc
            a = (a + t) - t := by abel
            _ = u - (u - z) := by rw [heq]
            _ = z := by abel
        rwa [← h]
      · intro hz
        exact ⟨z, hz, by dsimp only [t]; abel⟩
    dsimp only [g]
    rw [← et.sum_comp]
    refine Finset.sum_congr rfl fun W _ => ?_
    simp only [hmem W]
    rw [het W, hInv t W]
  have hsum :
      (∑ u : Torus d L, g u) = ∑ W : Finset (Torus d L), f.heavyLaw W * (W.card : ℝ) := by
    dsimp only [g]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W _ => ?_
    calc
      (∑ u : Torus d L, if u ∈ W then f.heavyLaw W else 0)
        = ∑ _u ∈ W, f.heavyLaw W := by
            rw [← Finset.sum_filter]
            congr 1
            ext u
            simp
      _ = f.heavyLaw W * (W.card : ℝ) := by simp [mul_comm]
  have hsum_const : (∑ u : Torus d L, g u) = ((L ^ d : ℕ) : ℝ) * g z := by
    calc
      (∑ u : Torus d L, g u) = ∑ _u : Torus d L, g z := Finset.sum_congr rfl fun u _ => hg_const u
      _ = ((L ^ d : ℕ) : ℝ) * g z := by
          have hcard : (Finset.univ : Finset (Torus d L)).card = L ^ d := by simp [Torus]
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hN_ne : ((L ^ d : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (pow_pos hL_pos d)).ne'
  dsimp only [heavyDensityFinite]
  rw [← hsum, hsum_const, mul_div_cancel_left₀ _ hN_ne]

private lemma canonicalAgreementL_eq_state {d L : ℕ} [NeZero L]
    (U : Repulsion) (T : ℝ) (hT : 0 < T) (μ nh : ℝ) (hnh : nh ∈ Set.Ioo (0 : ℝ) 1)
    (x y : Lattice d) :
    let f := canonicalState d L U T hT μ nh hnh
    canonicalAgreementL d L U T μ nh x y =
      1 - 2 * heavyDensityFinite f + 2 * pairHeavyFinite f x y := by
  intro f
  have hInv := canonicalState_heavyLaw_translate (d := d) (L := L) U T hT μ nh hnh
  have hm1 := translation_inv_site_marginal f hInv (toTorus L x)
  have hm2 := translation_inv_site_marginal f hInv (toTorus L y)
  have hag :
      canonicalAgreementL d L U T μ nh x y =
        ∑ W : Finset (Torus d L),
          if (toTorus L x ∈ W ↔ toTorus L y ∈ W) then f.heavyLaw W else 0 := by
    let SL := Finset.univ.filter fun W : Finset (Torus d L) =>
      W.card = Nat.floor (nh * ((L ^ d : ℕ) : ℝ))
    let ZL := ∑ W ∈ SL, Real.exp (fermionLogZ d L U T μ W)
    dsimp only [canonicalAgreementL]
    change (∑ W ∈ SL,
        (if (toTorus L x ∈ W ↔ toTorus L y ∈ W) then (1 : ℝ) else 0) *
          Real.exp (fermionLogZ d L U T μ W)) / ZL = _
    rw [Finset.sum_div,
      show SL = Finset.univ.filter (fun W : Finset (Torus d L) =>
        W.card = Nat.floor (nh * ((L ^ d : ℕ) : ℝ))) from rfl,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun W _ => ?_
    have hfW : f.heavyLaw W =
        if W ∈ SL then Real.exp (fermionLogZ d L U T μ W) / ZL else 0 := rfl
    rw [hfW]
    have hmem : (W.card = Nat.floor (nh * ((L ^ d : ℕ) : ℝ))) ↔ W ∈ SL := by
      simp only [SL, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hW : W ∈ SL
    · have hW' : W.card = Nat.floor (nh * ((L ^ d : ℕ) : ℝ)) := hmem.mpr hW
      rw [if_pos hW', if_pos hW]
      by_cases hiff : (toTorus L x ∈ W ↔ toTorus L y ∈ W)
      · rw [if_pos hiff, if_pos hiff, one_mul]
      · rw [if_neg hiff, if_neg hiff, zero_mul, zero_div]
    · have hW' : ¬ (W.card = Nat.floor (nh * ((L ^ d : ℕ) : ℝ))) := fun h => hW (hmem.mp h)
      rw [if_neg hW', if_neg hW, ite_self]
  rw [hag]
  have hpoint :
      ∀ W : Finset (Torus d L),
        (if (toTorus L x ∈ W ↔ toTorus L y ∈ W) then f.heavyLaw W else 0) =
          f.heavyLaw W -
            (if toTorus L x ∈ W then f.heavyLaw W else 0) -
            (if toTorus L y ∈ W then f.heavyLaw W else 0) +
            2 * (if toTorus L x ∈ W ∧ toTorus L y ∈ W then f.heavyLaw W else 0) := by
    intro W
    by_cases h1 : toTorus L x ∈ W <;> by_cases h2 : toTorus L y ∈ W <;> simp [h1, h2] <;> ring
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [f.heavyLaw_sum, hm1, hm2]
  dsimp only [pairHeavyFinite]
  ring

private lemma canonicalAgreement_mem_Icc {d L : ℕ} (U : Repulsion) (T μ nh : ℝ)
    (x y : Lattice d) :
    canonicalAgreement d L U T μ nh x y ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hL : 3 ≤ L
  · letI : NeZero L := neZeroOfThreeLe hL
    rw [canonicalAgreement, dif_pos hL]
    dsimp only [canonicalAgreementL]
    let S := Finset.univ.filter fun W : Finset (Torus d L) =>
      W.card = Nat.floor (nh * ((L ^ d : ℕ) : ℝ))
    let num := ∑ W ∈ S,
      (if (toTorus L x ∈ W ↔ toTorus L y ∈ W) then (1 : ℝ) else 0) *
        Real.exp (fermionLogZ d L U T μ W)
    let den := ∑ W ∈ S, Real.exp (fermionLogZ d L U T μ W)
    have hnum0 : 0 ≤ num := Finset.sum_nonneg fun W _ => by
      by_cases h : (toTorus L x ∈ W ↔ toTorus L y ∈ W)
      · rw [if_pos h, one_mul]; exact (Real.exp_pos _).le
      · rw [if_neg h, zero_mul]
    have hden0 : 0 ≤ den := Finset.sum_nonneg fun W _ => (Real.exp_pos _).le
    have hle : num ≤ den := Finset.sum_le_sum fun W _ => by
      by_cases h : (toTorus L x ∈ W ↔ toTorus L y ∈ W)
      · rw [if_pos h, one_mul]
      · rw [if_neg h, zero_mul]; exact (Real.exp_pos _).le
    refine ⟨div_nonneg hnum0 hden0, ?_⟩
    rcases eq_or_lt_of_le hden0 with h0 | hpos
    · change num / den ≤ 1
      rw [← h0, div_zero]
      exact zero_le_one
    · exact (div_le_one hpos).mpr hle
  · rw [canonicalAgreement, dif_neg hL]
    exact ⟨le_rfl, zero_le_one⟩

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
                    Filter.atTop := by
  obtain ⟨U₀, hU₀_pos, h13a⟩ := theorem_1_3_a d hd K hK_comp hK_sub hEnt hConv sys
  refine ⟨U₀, hU₀_pos, fun ν hν0 hν1 => ?_⟩
  obtain ⟨T₀, hT₀_pos, h13a_ν⟩ := h13a (ν / 2) (by linarith) (by linarith)
  refine ⟨T₀, hT₀_pos, fun μ hμ U hU T hT hT_le nh hnh x y => ?_⟩
  obtain ⟨μh_star, htrans_ν2, heq_states⟩ := h13a_ν μ hμ U hU T hT hT_le
  have hnh_Ioo : nh ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hnh.1], by linarith [hnh.2]⟩
  have hfc_eq :=
    canonicalFreeEnergy_eq_affine hd hT (sys U T hT) μ ν μh_star nh hν0 hnh hν1 htrans_ν2
  let u : ℕ → ℝ := fun L => canonicalAgreement d L U T μ nh x y
  have hu_lo : ∀ L, 0 ≤ u L := fun L =>
    (canonicalAgreement_mem_Icc (d := d) (L := L) U T μ nh x y).1
  have hu_hi : ∀ L, u L ≤ 1 := fun L =>
    (canonicalAgreement_mem_Icc (d := d) (L := L) U T μ nh x y).2
  obtain ⟨x_seq, hx_lim, hx_top⟩ :=
    exists_seq_tendsto_liminf (f := Filter.atTop) (u := u)
      (Filter.isBoundedUnder_of_eventually_le (Filter.Eventually.of_forall hu_hi)).isCoboundedUnder_ge
      (Filter.isBoundedUnder_of_eventually_ge (Filter.Eventually.of_forall hu_lo))
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp (hx_top.eventually (Filter.eventually_ge_atTop 3))
  let Lseq : ℕ → ℕ := fun n => x_seq (n + N₀)
  have hL3 : ∀ n, 3 ≤ Lseq n := fun n => hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  have hshift : Filter.Tendsto (fun n : ℕ => n + N₀) Filter.atTop Filter.atTop :=
    Filter.tendsto_add_atTop_nat N₀
  have hLtop : Filter.Tendsto Lseq Filter.atTop Filter.atTop := hx_top.comp hshift
  have hu_Lseq : Filter.Tendsto (u ∘ Lseq) Filter.atTop (nhds (Filter.liminf u Filter.atTop)) :=
    hx_lim.comp hshift
  let fseq : ∀ n, letI : NeZero (Lseq n) := neZeroOfThreeLe (hL3 n); State d (Lseq n) U :=
    fun n =>
      letI : NeZero (Lseq n) := neZeroOfThreeLe (hL3 n)
      canonicalState d (Lseq n) U T hT μ nh hnh_Ioo
  have hInv :
      ∀ n,
        letI : NeZero (Lseq n) := neZeroOfThreeLe (hL3 n)
        ∀ (t : Torus d (Lseq n)) (W : Finset (Torus d (Lseq n))),
          (fseq n).heavyLaw (W.image (· + t)) = (fseq n).heavyLaw W := by
    intro n
    letI : NeZero (Lseq n) := neZeroOfThreeLe (hL3 n)
    exact canonicalState_heavyLaw_translate (d := d) (L := Lseq n) U T hT μ nh hnh_Ioo
  obtain ⟨sub, ω, hsub_mono, hheavy_lim, _helec_lim, hpair_lim, hfe_lsc⟩ :=
    (sys U T hT).extract_limit Lseq hL3 hLtop fseq hInv
  have hsub_top : Filter.Tendsto sub Filter.atTop Filter.atTop := hsub_mono.tendsto_atTop
  have hLsub_top : Filter.Tendsto (fun n => Lseq (sub n)) Filter.atTop Filter.atTop :=
    hLtop.comp hsub_top
  have hfe_tendsto_L :
      Filter.Tendsto
        (fun L : ℕ =>
          if h : 3 ≤ L then
            letI : NeZero L := neZeroOfThreeLe h
            freeEnergyFunc d L U T μ μh_star (canonicalState d L U T hT μ nh hnh_Ioo) /
              ((L ^ d : ℕ) : ℝ)
          else 0)
        Filter.atTop (nhds (-pressure d U T μ μh_star)) := by
    have hlim :
        Filter.Tendsto
          (fun L : ℕ =>
            -μh_star * (((Nat.floor (nh * ((L ^ d : ℕ) : ℝ)) : ℕ) : ℝ) / ((L ^ d : ℕ) : ℝ)) +
              canonicalFreeEnergyNat d L U T μ nh)
          Filter.atTop (nhds (-μh_star * nh + canonicalFreeEnergy d U T μ nh)) :=
      (tendsto_const_nhds.mul (tendsto_floor_mul_div d hd nh hnh_Ioo.1.le)).add
        ((sys U T hT).canonical_tendsto μ nh hnh_Ioo)
    have htarget : -μh_star * nh + canonicalFreeEnergy d U T μ nh = -pressure d U T μ μh_star := by
      rw [hfc_eq]
      ring
    rw [htarget] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with L hL
    rw [dif_pos hL, canonicalFreeEnergyNat, dif_pos hL]
    letI : NeZero L := neZeroOfThreeLe hL
    exact (canonicalState_freeEnergy_eq (d := d) (L := L) U T hT μ μh_star nh hnh_Ioo).symm
  have hfe_sub_lim :
      Filter.Tendsto
        (fun n : ℕ =>
          letI : NeZero (Lseq (sub n)) := neZeroOfThreeLe (hL3 (sub n))
          freeEnergyFunc d (Lseq (sub n)) U T μ μh_star (fseq (sub n)) /
            (((Lseq (sub n)) ^ d : ℕ) : ℝ))
        Filter.atTop (nhds (-pressure d U T μ μh_star)) := by
    have hcomp := hfe_tendsto_L.comp hLsub_top
    refine hcomp.congr fun n => ?_
    dsimp only [Function.comp_apply, fseq]
    exact dif_pos (hL3 (sub n))
  have hω_ub : freeEnergyDensity (sys U T hT) ω μ μh_star ≤ -pressure d U T μ μh_star := by
    by_contra hlt
    push_neg at hlt
    let M : ℝ := (-pressure d U T μ μh_star + freeEnergyDensity (sys U T hT) ω μ μh_star) / 2
    have hM_gt : -pressure d U T μ μh_star < M := by dsimp only [M]; linarith
    have hev :
        ∀ᶠ n : ℕ in Filter.atTop,
          letI : NeZero (Lseq (sub n)) := neZeroOfThreeLe (hL3 (sub n))
          freeEnergyFunc d (Lseq (sub n)) U T μ μh_star (fseq (sub n)) /
            (((Lseq (sub n)) ^ d : ℕ) : ℝ) ≤ M :=
      hfe_sub_lim.eventually (Iic_mem_nhds hM_gt)
    have hle := hfe_lsc μ μh_star M hev
    change freeEnergyDensity (sys U T hT) ω μ μh_star ≤ M at hle
    dsimp only [M] at hle
    linarith
  have hω_lb := universal_inf_variational_lower hT (sys U T hT) ω μ μh_star
  have hω_eq : IsEquilibrium (sys U T hT) μ μh_star ω := le_antisymm hω_ub hω_lb
  have hdis_ω : disagreeProb (sys U T hT) ω x y ≤ ν / 2 := (heq_states ω hω_eq).1 x y
  have hu_sub_lim1 :
      Filter.Tendsto (fun n : ℕ => u (Lseq (sub n))) Filter.atTop
        (nhds (Filter.liminf u Filter.atTop)) :=
    hu_Lseq.comp hsub_top
  have hu_sub_lim2 :
      Filter.Tendsto (fun n : ℕ => u (Lseq (sub n))) Filter.atTop
        (nhds (1 - disagreeProb (sys U T hT) ω x y)) := by
    have hlim :
        Filter.Tendsto
          (fun n : ℕ =>
            letI : NeZero (Lseq (sub n)) := neZeroOfThreeLe (hL3 (sub n))
            1 - 2 * heavyDensityFinite (fseq (sub n)) + 2 * pairHeavyFinite (fseq (sub n)) x y)
          Filter.atTop
          (nhds (1 - 2 * (sys U T hT).heavyDensity ω + 2 * (sys U T hT).pairHeavy ω (y - x))) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hheavy_lim)).add
        (tendsto_const_nhds.mul (hpair_lim x y))
    have heq_target :
        1 - 2 * (sys U T hT).heavyDensity ω + 2 * (sys U T hT).pairHeavy ω (y - x) =
          1 - disagreeProb (sys U T hT) ω x y := by
      dsimp only [disagreeProb]
      ring
    rw [heq_target] at hlim
    refine hlim.congr fun n => ?_
    letI : NeZero (Lseq (sub n)) := neZeroOfThreeLe (hL3 (sub n))
    dsimp only [u, fseq]
    rw [canonicalAgreement, dif_pos (hL3 (sub n))]
    exact (canonicalAgreementL_eq_state (d := d) (L := Lseq (sub n)) U T hT μ nh hnh_Ioo x y).symm
  have hliminf_eq :
      Filter.liminf u Filter.atTop = 1 - disagreeProb (sys U T hT) ω x y :=
    tendsto_nhds_unique hu_sub_lim1 hu_sub_lim2
  dsimp only [u] at hliminf_eq
  linarith [hliminf_eq, hdis_ω, hν0]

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
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  obtain ⟨U₀, hU₀_pos, h13b⟩ :=
    theorem_1_3_b d hd {μ} isCompact_singleton (Set.singleton_subset_iff.mpr hμ) hEnt hConv sys
  refine ⟨U₀, hU₀_pos, fun U hU nh hnh => ?_⟩
  let a (T : ℝ) (x y : Lattice d) : ℝ :=
    Filter.liminf (fun L : ℕ => canonicalAgreement d L U T μ nh x y) Filter.atTop
  have ha_bounds : ∀ (T : ℝ) (x y : Lattice d), 0 ≤ a T x y ∧ a T x y ≤ 1 := by
    intro T x y
    have hlo : ∀ᶠ L : ℕ in Filter.atTop, 0 ≤ canonicalAgreement d L U T μ nh x y :=
      Filter.Eventually.of_forall fun L =>
        (canonicalAgreement_mem_Icc (d := d) (L := L) U T μ nh x y).1
    have hhi : ∀ᶠ L : ℕ in Filter.atTop, canonicalAgreement d L U T μ nh x y ≤ 1 :=
      Filter.Eventually.of_forall fun L =>
        (canonicalAgreement_mem_Icc (d := d) (L := L) U T μ nh x y).2
    exact ⟨liminf_ge_of_eventually_ge hlo hhi, liminf_le_of_eventually_le hlo hhi⟩
  let S (T : ℝ) (R : ℕ) : Set ℝ :=
    {v : ℝ | ∃ x y : Lattice d, R ≤ l1Dist x y ∧ v = a T x y}
  have hS_ne : ∀ (T : ℝ) (R : ℕ), (S T R).Nonempty := by
    intro T R
    let x₀ : Lattice d := fun _ => 0
    let y₀ : Lattice d := fun _ => (R : ℤ)
    have hdist : R ≤ l1Dist x₀ y₀ := by
      have hcalc : l1Dist x₀ y₀ = d * R := by
        dsimp only [l1Dist, x₀, y₀]
        have hterm : ((0 : ℤ) - (R : ℤ)).natAbs = R := by omega
        rw [Finset.sum_const_nat (fun _ _ => hterm), Finset.card_univ, Fintype.card_fin]
      rw [hcalc]
      calc
        R = 1 * R := (Nat.one_mul R).symm
        _ ≤ d * R := Nat.mul_le_mul_right R (by omega)
    exact ⟨a T x₀ y₀, x₀, y₀, hdist, rfl⟩
  have hS_bdd : ∀ (T : ℝ) (R : ℕ), BddBelow (S T R) := by
    intro T R
    refine ⟨0, ?_⟩
    rintro v ⟨x, y, _, rfl⟩
    exact (ha_bounds T x y).1
  have hsInf_bounds : ∀ (T : ℝ) (R : ℕ), 0 ≤ sInf (S T R) ∧ sInf (S T R) ≤ 1 := by
    intro T R
    refine ⟨?_, ?_⟩
    · refine le_csInf (hS_ne T R) ?_
      rintro v ⟨x, y, _, rfl⟩
      exact (ha_bounds T x y).1
    · rcases hS_ne T R with ⟨v, hv⟩
      rcases hv with ⟨x, y, hdist, rfl⟩
      exact le_trans (csInf_le (hS_bdd T R) ⟨x, y, hdist, rfl⟩) (ha_bounds T x y).2
  rw [Metric.tendsto_nhds]
  intro ε hε
  let ν : ℝ := min (ε / 2) (min (1 / 4) (min nh (1 - nh)))
  have hν0 : 0 < ν :=
    lt_min (by linarith) (lt_min (by norm_num) (lt_min hnh.1 (by linarith [hnh.2])))
  have hν1 : ν ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hnh_Icc : nh ∈ Set.Icc ν (1 - ν) := by
    have h1 : ν ≤ nh :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 : ν ≤ 1 - nh :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    exact ⟨h1, by linarith⟩
  obtain ⟨T₀, hT₀_pos, h13b_ν⟩ := h13b ν hν0 hν1
  have hev : ∀ᶠ T : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < T ∧ T ≤ T₀ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hT₀_pos)] with T hT1 hT2
    exact ⟨hT1, hT2⟩
  refine hev.mono fun T ⟨hT_pos, hT_le⟩ => ?_
  have hsInf_ge : ∀ R : ℕ, 1 - ν ≤ sInf (S T R) := by
    intro R
    refine le_csInf (hS_ne T R) ?_
    rintro v ⟨x, y, _, rfl⟩
    exact h13b_ν μ (Set.mem_singleton μ) U hU T hT_pos hT_le nh hnh_Icc x y
  have hg_lo : 1 - ν ≤ Filter.liminf (fun R : ℕ => sInf (S T R)) Filter.atTop :=
    liminf_ge_of_eventually_ge
      (Filter.Eventually.of_forall hsInf_ge)
      (Filter.Eventually.of_forall fun R => (hsInf_bounds T R).2)
  have hg_hi : Filter.liminf (fun R : ℕ => sInf (S T R)) Filter.atTop ≤ 1 :=
    liminf_le_of_eventually_le
      (Filter.Eventually.of_forall fun R => (hsInf_bounds T R).1)
      (Filter.Eventually.of_forall fun R => (hsInf_bounds T R).2)
  rw [Real.dist_eq, abs_lt]
  have hν_lt : ν < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  dsimp only [S, a] at hg_lo hg_hi
  exact ⟨by linarith, by linarith⟩

end FalicovKimball
