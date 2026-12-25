/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import FalicovKimball.Defs.Model

/-!
# Track A1: Surface Energy Bound (Lemma 2.1) and Free-Band Dispersion Estimates

Proves Lemma 2.1 (`lemma_2_1`) completely from Lean's three standard axioms via finite-sum
Fourier transforms on `[-π, π]^d`, the explicit uniform small-`q` slab volume estimate, and
compactness for large `q`. Also provides free-band Fourier convergence helpers on the torus.
-/

@[expose] public section

namespace FalicovKimball

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory Filter Topology

/-! ### Private helpers: the unit torus -/

/-- The torus `(ℝ / ℤ)^d`. -/
private abbrev TT (d : ℕ) : Type := Fin d → UnitAddCircle

/-- The normalized Haar measure on `(ℝ / ℤ)^d`. -/
private noncomputable abbrev nuT (d : ℕ) : Measure (TT d) :=
  Measure.pi fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-- The projection `ℝ^d → (ℝ / ℤ)^d`. -/
private def pk {d : ℕ} (y : Fin d → ℝ) : TT d := fun j => ((y j : ℝ) : UnitAddCircle)

/-- The dispersion as a function on the unit torus. -/
private noncomputable def nE (d : ℕ) (x : TT d) : ℝ :=
  -2 * ∑ j : Fin d, (fourier 1 (x j) : ℂ).re

private lemma fourier_mk (n : ℤ) (t : ℝ) :
    (fourier n ((t : ℝ) : UnitAddCircle) : ℂ) =
      Complex.exp (((2 * Real.pi * (n * t) : ℝ) : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

private lemma nE_pk {d : ℕ} (y : Fin d → ℝ) :
    nE d (pk y) = dispersion d (fun j => 2 * Real.pi * y j) := by
  unfold nE dispersion pk
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fourier_mk, Complex.exp_ofReal_mul_I_re, Int.cast_one, one_mul]

private lemma nE_cont (d : ℕ) : Continuous (nE d) := by
  unfold nE
  refine continuous_const.mul (continuous_finsetSum _ fun j _ => ?_)
  exact Complex.continuous_re.comp
    ((map_continuous (fourier (T := (1 : ℝ)) 1)).comp (continuous_apply j))

private lemma disp_cont (d : ℕ) : Continuous (dispersion d) := by
  unfold dispersion
  exact continuous_const.mul
    (continuous_finsetSum _ fun j _ => Real.continuous_cos.comp (continuous_apply j))

private lemma int_of_cont {X E : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E]
    [SecondCountableTopologyEither X E] {ν : Measure X} [IsFiniteMeasure ν]
    {f : X → E} (hf : Continuous f) : Integrable f ν :=
  integrableOn_univ.1 (hf.continuousOn.integrableOn_compact isCompact_univ)

private lemma cell_int {d : ℕ} (f : TT d → ℝ) (a : Fin d → ℝ) :
    ∫ x, f x ∂nuT d =
      ∫ y in {y : Fin d → ℝ | ∀ i, y i ∈ Set.Ioc (a i) (a i + 1)}, f (pk y) :=
  UnitAddTorus.integral_preimage f a

open scoped Pointwise in
/-- Integrals over the Brillouin zone are integrals over the unit torus. -/
private lemma bz_int (d : ℕ) (φ : ℝ → ℝ) :
    (2 * Real.pi) ^ (-(d : ℝ)) * ∫ k in brillouinZone d, φ (dispersion d k) =
      ∫ x, φ (nE d x) ∂nuT d := by
  have h2 : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 := cell_int (fun x : TT d => φ (nE d x)) (fun _ => -(1 / 2 : ℝ))
  have h3 := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Fin d → ℝ))
    (fun k => φ (dispersion d k))
    {y : Fin d → ℝ | ∀ i, y i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)} h2
  have h4 : (2 * Real.pi) • {y : Fin d → ℝ | ∀ i, y i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)} =
      Set.pi Set.univ fun _ : Fin d => Set.Ioc (-Real.pi) Real.pi := by
    ext k
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ h2.ne']
    simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, Set.mem_Ioc, Set.mem_pi,
      Set.mem_univ, true_implies]
    refine forall_congr' fun i => ?_
    rw [inv_mul_eq_div, lt_div_iff₀ h2, div_le_iff₀ h2]
    constructor <;> rintro ⟨h5, h6⟩ <;> constructor <;> linarith
  have h5 : ∫ k in Set.pi Set.univ fun _ : Fin d => Set.Ioc (-Real.pi) Real.pi,
      φ (dispersion d k) = ∫ k in brillouinZone d, φ (dispersion d k) := by
    have h6 : (Set.pi Set.univ fun _ : Fin d => Set.Ioc (-Real.pi) Real.pi) =ᵐ[volume]
        brillouinZone d :=
      Measure.pi_Ioc_ae_eq_pi_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))
        (s := Set.univ) (f := fun _ => -Real.pi) (g := fun _ => Real.pi)
    exact setIntegral_congr_set h6
  rw [h4, h5, Module.finrank_fin_fun, smul_eq_mul] at h3
  rw [Real.rpow_neg h2.le, Real.rpow_natCast, h1, ← h3]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show φ (dispersion d ((2 * Real.pi) • y)) = φ (nE d (pk y))
  rw [nE_pk]
  rfl

/-! ### The density on the torus -/

private noncomputable def Nf (d : ℕ) (μ : ℝ) : ℝ :=
  ∫ x, (if nE d x < μ then (1 : ℝ) else 0) ∂nuT d

private lemma freeDensity_eq (d : ℕ) (μ : ℝ) : freeDensity d μ = Nf d μ := by
  have hm : MeasurableSet {k : Fin d → ℝ | dispersion d k < μ} :=
    (isOpen_lt (disp_cont d) continuous_const).measurableSet
  have h1 : (fun k : Fin d → ℝ => if dispersion d k < μ then (1 : ℝ) else 0) =
      Set.indicator {k : Fin d → ℝ | dispersion d k < μ} 1 := by
    funext k
    by_cases h : dispersion d k < μ
    · rw [if_pos h, Set.indicator_of_mem (show k ∈ {k | dispersion d k < μ} from h)]; rfl
    · rw [if_neg h, Set.indicator_of_notMem (show k ∉ {k | dispersion d k < μ} from h)]
  have h2 := bz_int d (fun t => if t < μ then (1 : ℝ) else 0)
  have h3 : ∫ k in brillouinZone d, (if dispersion d k < μ then (1 : ℝ) else 0) =
      (volume {k : Fin d → ℝ | k ∈ brillouinZone d ∧ dispersion d k < μ}).toReal := by
    rw [h1, integral_indicator_one hm, measureReal_restrict_apply hm, measureReal_def]
    congr 2
    ext k
    exact and_comm
  unfold Nf freeDensity
  rw [← h2, ← h3]

private lemma freePressureZero_eq (d : ℕ) (μ : ℝ) :
    freePressureZero d μ = ∫ x, max 0 (μ - nE d x) ∂nuT d :=
  bz_int d (fun t => max 0 (μ - t))

private lemma cos_level (a c : ℝ) : {t : ℝ | Real.cos (a + t) = c}.Countable := by
  rcases Set.eq_empty_or_nonempty {t : ℝ | Real.cos (a + t) = c} with h | ⟨t0, h0⟩
  · rw [h]; exact Set.countable_empty
  · refine ((Set.countable_range fun k : ℤ => 2 * (k : ℝ) * Real.pi + t0).union
      (Set.countable_range fun k : ℤ => 2 * (k : ℝ) * Real.pi - (a + t0) - a)).mono ?_
    intro t ht
    have h1 : Real.cos (a + t0) = Real.cos (a + t) := Eq.trans h0 (Eq.symm ht)
    obtain ⟨k, h | h⟩ := Real.cos_eq_cos_iff.1 h1
    · left; exact ⟨k, by show 2 * (k : ℝ) * Real.pi + t0 = t; linarith⟩
    · right; exact ⟨k, by show 2 * (k : ℝ) * Real.pi - (a + t0) - a = t; linarith⟩

private lemma lev_null {d : ℕ} (hd : 0 < d) (c : ℝ) :
    ∀ᵐ k : Fin d → ℝ, dispersion d k ≠ c := by
  have hs : MeasurableSet {k : Fin d → ℝ | dispersion d k ≠ c} :=
    (isOpen_ne_fun (disp_cont d) continuous_const).measurableSet
  let i0 : Fin d := ⟨0, hd⟩
  refine ae_mem_of_ae_add_linearMap_mem
    (LinearMap.toSpanSingleton ℝ (Fin d → ℝ) (Pi.single i0 1))
    (volume : Measure ℝ) (volume : Measure (Fin d → ℝ)) hs fun y => ?_
  rw [ae_iff]
  refine Set.Countable.measure_zero (Set.Countable.mono ?_ (cos_level (y i0)
    (-c / 2 - ∑ j ∈ Finset.univ.erase i0, Real.cos (y j)))) _
  intro t ht
  have h : dispersion d
      (y + LinearMap.toSpanSingleton ℝ (Fin d → ℝ) (Pi.single i0 1) t) = c :=
    by_contra fun h => ht h
  have e : ∑ j, Real.cos
      ((y + LinearMap.toSpanSingleton ℝ (Fin d → ℝ) (Pi.single i0 1) t) j) =
      Real.cos (y i0 + t) + ∑ j ∈ Finset.univ.erase i0, Real.cos (y j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    congr 1
    · simp [LinearMap.toSpanSingleton_apply]
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp [LinearMap.toSpanSingleton_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  unfold dispersion at h
  rw [e] at h
  show Real.cos (y i0 + t) = _
  linarith

private lemma nE_null {d : ℕ} (hd : 0 < d) (c : ℝ) : ∀ᵐ x ∂nuT d, nE d x ≠ c := by
  have hm : MeasurableSet {x : TT d | nE d x = c} :=
    (isClosed_eq (nE_cont d) continuous_const).measurableSet
  have h0 : ∫ k in brillouinZone d, (if dispersion d k = c then (1 : ℝ) else 0) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae (lev_null hd c)] with k hk
    rw [if_neg hk]; rfl
  have h := bz_int d (fun t => if t = c then (1 : ℝ) else 0)
  rw [h0, mul_zero] at h
  have h1 : (fun x : TT d => if nE d x = c then (1 : ℝ) else 0) =
      Set.indicator {x : TT d | nE d x = c} 1 := by
    funext k
    by_cases h : nE d k = c
    · rw [if_pos h, Set.indicator_of_mem (show k ∈ {k | nE d k = c} from h)]; rfl
    · rw [if_neg h, Set.indicator_of_notMem (show k ∉ {k | nE d k = c} from h)]
  rw [h1, integral_indicator_one hm, measureReal_def] at h
  have h2 : nuT d {x : TT d | nE d x = c} = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).1 h.symm).resolve_right (measure_ne_top _ _)
  rw [ae_iff]
  have h3 : {x : TT d | ¬ nE d x ≠ c} = {x : TT d | nE d x = c} := by
    ext x; exact not_not
  rw [h3]; exact h2

private lemma ind_int (d : ℕ) (μ : ℝ) :
    Integrable (fun x : TT d => if nE d x < μ then (1 : ℝ) else 0) (nuT d) := by
  refine Integrable.of_bound (Measurable.ite
    (isOpen_lt (nE_cont d) continuous_const).measurableSet measurable_const
    measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
  split_ifs <;> simp

private lemma nE_bound {d : ℕ} (x : TT d) : |nE d x| ≤ 2 * (d : ℝ) := by
  have h : ∀ j : Fin d, |(fourier 1 (x j) : ℂ).re| ≤ 1 := fun j => by
    refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
    rw [fourier_apply]
    exact Circle.norm_coe _
  unfold nE
  rw [abs_mul, abs_neg, abs_two]
  have h1 : |∑ j : Fin d, (fourier 1 (x j) : ℂ).re| ≤ ∑ _j : Fin d, (1 : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h j)
  have h2 : ∑ _j : Fin d, (1 : ℝ) = d := by simp
  rw [h2] at h1
  linarith

private lemma Nf_mono (d : ℕ) : Monotone (Nf d) := by
  intro a b hab
  refine integral_mono (ind_int d a) (ind_int d b) fun x => ?_
  show (if nE d x < a then (1 : ℝ) else 0) ≤ if nE d x < b then (1 : ℝ) else 0
  by_cases h1 : nE d x < a
  · rw [if_pos h1, if_pos (h1.trans_le hab)]
  · rw [if_neg h1]; split_ifs <;> norm_num

private lemma Nf_nonneg (d : ℕ) (μ : ℝ) : 0 ≤ Nf d μ :=
  integral_nonneg fun x => by
    show (0 : ℝ) ≤ if nE d x < μ then (1 : ℝ) else 0
    split_ifs <;> norm_num

private lemma Nf_le_one (d : ℕ) (μ : ℝ) : Nf d μ ≤ 1 := by
  have h : Nf d μ ≤ ∫ _x, (1 : ℝ) ∂nuT d := by
    refine integral_mono (ind_int d μ) (integrable_const _) fun x => ?_
    show (if nE d x < μ then (1 : ℝ) else 0) ≤ 1
    split_ifs <;> norm_num
  simpa using h

private lemma Nf_zero (d : ℕ) {μ : ℝ} (h : μ ≤ -(2 * (d : ℝ))) : Nf d μ = 0 := by
  unfold Nf
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  have h1 := (abs_le.1 (nE_bound x)).1
  show (if nE d x < μ then (1 : ℝ) else 0) = 0
  rw [if_neg (by linarith)]

private lemma Nf_one {d : ℕ} (hd : 0 < d) {μ : ℝ} (h : 2 * (d : ℝ) ≤ μ) : Nf d μ = 1 := by
  have h2 : Nf d μ = ∫ _x, (1 : ℝ) ∂nuT d := by
    unfold Nf
    refine integral_congr_ae ?_
    filter_upwards [nE_null hd μ] with x hx
    have h1 := (abs_le.1 (nE_bound x)).2
    rw [if_pos (lt_of_le_of_ne (h1.trans h) hx)]
  rw [h2]; simp

private lemma Nf_cont {d : ℕ} (hd : 0 < d) : Continuous (Nf d) := by
  refine continuous_iff_continuousAt.2 fun μ0 => ?_
  refine continuousAt_of_dominated (bound := fun _ => (1 : ℝ))
    (Eventually.of_forall fun μ => (ind_int d μ).aestronglyMeasurable)
    (Eventually.of_forall fun μ => ae_of_all _ fun x => ?_) (integrable_const _) ?_
  · split_ifs <;> simp
  · filter_upwards [nE_null hd μ0] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · exact (continuousAt_const (y := (1 : ℝ))).congr
        ((eventually_gt_nhds h).mono fun μ hμ => (if_pos hμ).symm)
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        ((eventually_lt_nhds h).mono fun μ hμ => (if_neg (not_lt.2 (le_of_lt hμ))).symm)

private lemma level_point {d : ℕ} (hd : 0 < d) {m : ℝ} (h1 : -(2 * (d : ℝ)) ≤ m)
    (h2 : m ≤ 2 * (d : ℝ)) :
    -2 * ((d : ℝ) * Real.cos (Real.arccos (-m / (2 * d)))) = m := by
  have hd' : (0 : ℝ) < 2 * d := by positivity
  rw [Real.cos_arccos (by rw [le_div_iff₀ hd']; linarith) (by rw [div_le_iff₀ hd']; linarith)]
  field_simp

private lemma Nf_strict {d : ℕ} (hd : 0 < d) {a b : ℝ} (ha : -(2 * (d : ℝ)) ≤ a) (hab : a < b)
    (hb : b ≤ 2 * (d : ℝ)) : Nf d a < Nf d b := by
  have hU : IsOpen {x : TT d | a < nE d x ∧ nE d x < b} :=
    (isOpen_lt continuous_const (nE_cont d)).inter (isOpen_lt (nE_cont d) continuous_const)
  have hne : {x : TT d | a < nE d x ∧ nE d x < b}.Nonempty := by
    refine ⟨pk fun _ => Real.arccos (-((a + b) / 2) / (2 * d)) / (2 * Real.pi), ?_⟩
    have h3 : nE d (pk fun _ : Fin d => Real.arccos (-((a + b) / 2) / (2 * d)) / (2 * Real.pi)) =
        (a + b) / 2 := by
      rw [nE_pk]
      unfold dispersion
      have h4 : 2 * Real.pi * (Real.arccos (-((a + b) / 2) / (2 * d)) / (2 * Real.pi)) =
          Real.arccos (-((a + b) / 2) / (2 * d)) :=
        mul_div_cancel₀ _ (by positivity)
      simp only [h4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact level_point hd (by linarith) (by linarith)
    show a < nE d _ ∧ nE d _ < b
    rw [h3]
    constructor <;> linarith
  have hpos : 0 < (nuT d).real {x : TT d | a < nE d x ∧ nE d x < b} :=
    ENNReal.toReal_pos (hU.measure_pos _ hne).ne' (measure_ne_top _ _)
  have hle : (nuT d).real {x : TT d | a < nE d x ∧ nE d x < b} ≤ Nf d b - Nf d a := by
    rw [← integral_indicator_one hU.measurableSet]
    unfold Nf
    rw [← integral_sub (ind_int d b) (ind_int d a)]
    refine integral_mono (show Integrable (Set.indicator _ (1 : TT d → ℝ)) (nuT d) from
      (integrable_const (1 : ℝ)).indicator hU.measurableSet)
      ((ind_int d b).sub (ind_int d a)) fun x => ?_
    show Set.indicator {x : TT d | a < nE d x ∧ nE d x < b} (1 : TT d → ℝ) x ≤
      (if nE d x < b then (1 : ℝ) else 0) - if nE d x < a then (1 : ℝ) else 0
    by_cases hx : a < nE d x ∧ nE d x < b
    · rw [Set.indicator_of_mem (show x ∈ {x : TT d | a < nE d x ∧ nE d x < b} from hx),
        if_pos hx.2, if_neg (not_lt.2 hx.1.le), sub_zero]
      exact le_refl _
    · rw [Set.indicator_of_notMem (show x ∉ {x : TT d | a < nE d x ∧ nE d x < b} from hx)]
      by_cases h1 : nE d x < a
      · rw [if_pos h1, if_pos (h1.trans hab)]; norm_num
      · rw [if_neg h1]; split_ifs <;> norm_num
  linarith

private lemma max_zero_abs' (a : ℝ) : max 0 |a| = |a| := max_eq_right (abs_nonneg a)

private lemma Nf_unif {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, |x - y| < δ → |Nf d x - Nf d y| < ε := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    ((Nf_cont hd).continuousOn (s := Set.Icc (-(2 * (d : ℝ))) (2 * (d : ℝ))))
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, h⟩ := hu ε hε
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hc : ∀ x : ℝ, Nf d (max (-(2 * (d : ℝ))) (min x (2 * (d : ℝ)))) = Nf d x := by
    intro x
    rcases le_total x (-(2 * (d : ℝ))) with h1 | h1
    · rw [min_eq_left (by linarith), max_eq_left h1, Nf_zero d le_rfl, Nf_zero d h1]
    · rcases le_total x (2 * (d : ℝ)) with h2 | h2
      · rw [min_eq_left h2, max_eq_right h1]
      · rw [min_eq_right h2, max_eq_right (by linarith), Nf_one hd le_rfl, Nf_one hd h2]
  have hm : ∀ x : ℝ, max (-(2 * (d : ℝ))) (min x (2 * (d : ℝ))) ∈
      Set.Icc (-(2 * (d : ℝ))) (2 * (d : ℝ)) := fun x =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  refine ⟨δ, hδ, fun x y hxy => ?_⟩
  have h1 := abs_max_sub_max_le_max (-(2 * (d : ℝ))) (min x (2 * (d : ℝ)))
    (-(2 * (d : ℝ))) (min y (2 * (d : ℝ)))
  have h2 := abs_min_sub_min_le_max x (2 * (d : ℝ)) y (2 * (d : ℝ))
  rw [sub_self, abs_zero, max_zero_abs'] at h1
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h2
  have h3 := h _ (hm x) _ (hm y) (by rw [Real.dist_eq]; linarith)
  rw [Real.dist_eq, hc, hc] at h3
  exact h3

private lemma pressure_deriv {d : ℕ} (hd : 0 < d) (μ : ℝ) :
    HasDerivAt (freePressureZero d) (Nf d μ) μ := by
  have hf : freePressureZero d = fun m => ∫ x, max 0 (m - nE d x) ∂nuT d :=
    funext (freePressureZero_eq d)
  have hc : ∀ m : ℝ, Continuous fun x : TT d => max 0 (m - nE d x) := fun m =>
    continuous_const.max (continuous_const.sub (nE_cont d))
  rw [hf]
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (μ := nuT d)
    (F := fun m (x : TT d) => max 0 (m - nE d x)) (x₀ := μ) (s := Set.univ)
    (bound := fun _ => (1 : ℝ)) (F' := fun x => if nE d x < μ then (1 : ℝ) else 0)
    Filter.univ_mem (Eventually.of_forall fun m => (int_of_cont (hc m)).aestronglyMeasurable)
    (int_of_cont (hc μ)) (ind_int d μ).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    (integrable_const _) ?_).2
  · refine LipschitzOnWith.of_dist_le_mul fun a _ b _ => ?_
    have h := abs_max_sub_max_le_max 0 (a - nE d x) 0 (b - nE d x)
    rw [sub_self, abs_zero, max_zero_abs', sub_sub_sub_cancel_right] at h
    show dist (max 0 (a - nE d x)) (max 0 (b - nE d x)) ≤
      ((Real.nnabs 1 : NNReal) : ℝ) * dist a b
    rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, abs_one, one_mul]
    exact h
  · filter_upwards [nE_null hd μ] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · rw [if_pos h]
      refine ((hasDerivAt_id μ).sub_const (nE d x)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds h] with m hm
      exact max_eq_right (sub_nonneg.2 (le_of_lt hm))
    · rw [if_neg (not_lt.2 (le_of_lt h))]
      refine (hasDerivAt_const μ (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds h] with m hm
      exact max_eq_left (sub_nonpos.2 (le_of_lt hm))

/-! ### Riemann sums -/

private lemma disp_lip {d : ℕ} {z w : Fin d → ℝ} {r : ℝ} (h : ∀ j, |z j - w j| ≤ r) :
    |dispersion d z - dispersion d w| ≤ 2 * (d : ℝ) * r := by
  unfold dispersion
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_neg, abs_two]
  have h1 : |∑ j : Fin d, (Real.cos (z j) - Real.cos (w j))| ≤ ∑ _j : Fin d, r :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => (Real.abs_cos_sub_cos_le _ _).trans (h j))
  have h2 : ∑ _j : Fin d, r = d * r := by simp
  rw [h2] at h1
  linarith

private lemma disp_bound {d : ℕ} (z : Fin d → ℝ) : |dispersion d z| ≤ 2 * (d : ℝ) := by
  unfold dispersion
  rw [abs_mul, abs_neg, abs_two]
  have h1 : |∑ j : Fin d, Real.cos (z j)| ≤ ∑ _j : Fin d, (1 : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => Real.abs_cos_le_one _)
  have h2 : ∑ _j : Fin d, (1 : ℝ) = d := by simp
  rw [h2] at h1
  linarith

/-- The cell of a grid point. -/
private def gC {d L : ℕ} (k : Torus d L) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun j => Set.Ioc (((k j).val : ℝ) / L) (((k j).val : ℝ) / L + 1 / L)

private lemma gC_union (d L : ℕ) [NeZero L] :
    (⋃ k : Torus d L, gC k) = {y : Fin d → ℝ | ∀ i, y i ∈ Set.Ioc (0 : ℝ) (0 + 1)} := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  ext y
  constructor
  · intro hy i
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hy
    have h1 := hk i (Set.mem_univ i)
    have h2 : ((k i).val : ℝ) + 1 ≤ L := by exact_mod_cast ZMod.val_lt (k i)
    have h3 : (0 : ℝ) ≤ ((k i).val : ℝ) / L := by positivity
    have h4 : ((k i).val : ℝ) / L + 1 / L ≤ 1 := by
      rw [← add_div]; exact (div_le_one hL).2 h2
    exact ⟨lt_of_le_of_lt h3 h1.1, by linarith [h1.2]⟩
  · intro hy
    refine Set.mem_iUnion.2 ⟨fun i => ((⌈y i * L⌉₊ - 1 : ℕ) : ZMod L), fun i _ => ?_⟩
    have h1 : (0 : ℝ) < y i := (hy i).1
    have h2 : y i ≤ 1 := by linarith [(hy i).2]
    have h3 : 0 < y i * L := mul_pos h1 hL
    have h4 : 0 < ⌈y i * L⌉₊ := Nat.ceil_pos.2 h3
    have h5 : ⌈y i * L⌉₊ ≤ L := Nat.ceil_le.2 (by nlinarith)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h4.ne'
    have h6 : y i * L ≤ (m : ℝ) + 1 := by
      have := Nat.le_ceil (y i * (L : ℝ))
      rw [hm] at this
      exact_mod_cast this
    have h7 : (m : ℝ) < y i * L := by
      have := Nat.ceil_lt_add_one h3.le
      rw [hm] at this
      push_cast at this
      linarith
    have h8 : (((⌈y i * L⌉₊ - 1 : ℕ) : ZMod L)).val = m := by
      have h9 : ⌈y i * L⌉₊ - 1 = m := by omega
      rw [h9]
      exact ZMod.val_natCast_of_lt (by omega)
    show y i ∈ Set.Ioc (((((⌈y i * L⌉₊ - 1 : ℕ) : ZMod L)).val : ℝ) / L)
      (((((⌈y i * L⌉₊ - 1 : ℕ) : ZMod L)).val : ℝ) / L + 1 / L)
    rw [h8]
    constructor
    · rw [div_lt_iff₀ hL]; exact h7
    · rw [← add_div, le_div_iff₀ hL]; exact h6

private lemma gC_disj (d L : ℕ) [NeZero L] :
    Pairwise (Function.onFun Disjoint (gC : Torus d L → Set (Fin d → ℝ))) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have key : ∀ (a b : ℕ) (t : ℝ), (a : ℝ) / L < t → t ≤ (b : ℝ) / L + 1 / L → a < b + 1 := by
    intro a b t h1 h2
    have h3 : (a : ℝ) / L < ((b : ℝ) + 1) / L := by rw [add_div]; linarith
    have h4 : (a : ℝ) < (b : ℝ) + 1 := (div_lt_div_iff_of_pos_right hL).1 h3
    exact_mod_cast h4
  intro k k' hne
  rw [Function.onFun, Set.disjoint_left]
  intro y h1 h2
  apply hne
  funext j
  apply ZMod.val_injective L
  have a := h1 j (Set.mem_univ j)
  have b := h2 j (Set.mem_univ j)
  have c1 := key _ _ _ a.1 b.2
  have c2 := key _ _ _ b.1 a.2
  omega

/-- A grid average is at most the integral of a function that dominates it on each cell. -/
private lemma grid_le (d L : ℕ) [NeZero L] (F : Torus d L → ℝ) (ψ : ℝ → ℝ) (hψ : Measurable ψ)
    (M : ℝ) (hb : ∀ k : Fin d → ℝ, |ψ (dispersion d k)| ≤ M)
    (h : ∀ (k : Torus d L) (z : Fin d → ℝ),
      (∀ j, |z j - torusMom L k j| ≤ 2 * Real.pi / L) → F k ≤ ψ (dispersion d z)) :
    (∑ k, F k) / ((L ^ d : ℕ) : ℝ) ≤ ∫ x, ψ (nE d x) ∂nuT d := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hpi := Real.pi_pos
  have hlin : Continuous fun y : Fin d → ℝ => fun j : Fin d => 2 * Real.pi * y j :=
    continuous_pi fun j => continuous_const.mul (continuous_apply j)
  have gm : Measurable fun y : Fin d → ℝ => ψ (dispersion d fun j => 2 * Real.pi * y j) :=
    hψ.comp ((disp_cont d).comp hlin).measurable
  have hCm : ∀ k : Torus d L, MeasurableSet (gC k) := fun k =>
    MeasurableSet.univ_pi fun j => measurableSet_Ioc
  have hfin : ∀ k : Torus d L, volume (gC k) ≠ ⊤ := fun k => by
    unfold gC
    rw [Real.volume_pi_Ioc]
    exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have hv : ∀ k : Torus d L, volume.real (gC k) = (((L ^ d : ℕ) : ℝ))⁻¹ := fun k => by
    have hab : (fun j : Fin d => ((k j).val : ℝ) / L) ≤
        fun j : Fin d => ((k j).val : ℝ) / L + 1 / L := fun j => by
      show ((k j).val : ℝ) / L ≤ ((k j).val : ℝ) / L + 1 / L
      have h0 : (0 : ℝ) ≤ 1 / L := by positivity
      linarith
    unfold gC
    rw [measureReal_def, Real.volume_pi_Ioc_toReal hab]
    simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    rw [one_div, inv_pow]
  have hint : ∀ k : Torus d L, IntegrableOn
      (fun y : Fin d → ℝ => ψ (dispersion d fun j => 2 * Real.pi * y j)) (gC k) := fun k => by
    haveI : IsFiniteMeasure (volume.restrict (gC k)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (hfin k).lt_top⟩
    exact Integrable.of_bound gm.aestronglyMeasurable M (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hb _)
  have hI : ∫ x, ψ (nE d x) ∂nuT d =
      ∑ k : Torus d L, ∫ y in gC k, ψ (dispersion d fun j => 2 * Real.pi * y j) := by
    rw [cell_int (fun x : TT d => ψ (nE d x)) (fun _ => 0),
      ← integral_iUnion_fintype hCm (gC_disj d L) hint, gC_union]
    simp only [nE_pk]
  rw [hI, Finset.sum_div]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [div_eq_mul_inv, ← hv k]
  refine setIntegral_ge_of_const_le_real (hCm k) (hfin k) (fun y hy => h k _ fun j => ?_) (hint k)
  have h1 := hy j (Set.mem_univ j)
  have h2 : 2 * Real.pi * y j - torusMom L k j = 2 * Real.pi * (y j - ((k j).val : ℝ) / L) := by
    unfold torusMom; ring
  have h3 : 2 * Real.pi / (L : ℝ) = 2 * Real.pi * (1 / L) := by ring
  have h4 : 0 < y j - ((k j).val : ℝ) / L := sub_pos.2 h1.1
  rw [h2, h3, abs_of_nonneg (mul_nonneg (by positivity) h4.le)]
  exact mul_le_mul_of_nonneg_left (by linarith [h1.2]) (by positivity)

private lemma mesh_small (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, 2 * (d : ℝ) * (2 * Real.pi / L) < η := by
  refine ((tendsto_const_div_atTop_nhds_zero_nat (2 * (d : ℝ) * (2 * Real.pi))).eventually_lt_const
    hη).mono fun L h => ?_
  have h1 : 2 * (d : ℝ) * (2 * Real.pi / L) = 2 * (d : ℝ) * (2 * Real.pi) / L := by ring
  rw [h1]; exact h

private lemma step_meas (a : ℝ) : Measurable fun t : ℝ => if t < a then (1 : ℝ) else 0 :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

private lemma grid_window (d L : ℕ) [NeZero L] {μ lam : ℝ} (hlam : 0 < lam)
    (hL : 2 * (d : ℝ) * (2 * Real.pi / L) < lam) :
    (((Finset.univ.filter fun k : Torus d L =>
      |dispersion d (torusMom L k) - μ| ≤ lam).card : ℝ) / ((L ^ d : ℕ) : ℝ)) ≤
      Nf d (μ + 2 * lam) - Nf d (μ - 2 * lam) := by
  rw [← Finset.sum_boole]
  have h := grid_le d L (fun k => if |dispersion d (torusMom L k) - μ| ≤ lam then (1 : ℝ) else 0)
    (fun t => (if t < μ + 2 * lam then (1 : ℝ) else 0) - if t < μ - 2 * lam then (1 : ℝ) else 0)
    ((step_meas _).sub (step_meas _)) 1 (fun k => by
      show |(if dispersion d k < μ + 2 * lam then (1 : ℝ) else 0) -
        if dispersion d k < μ - 2 * lam then (1 : ℝ) else 0| ≤ 1
      split_ifs <;> norm_num) (fun k z hz => by
      have hl := abs_le.1 (disp_lip hz)
      show (if |dispersion d (torusMom L k) - μ| ≤ lam then (1 : ℝ) else 0) ≤
        (if dispersion d z < μ + 2 * lam then (1 : ℝ) else 0) -
          if dispersion d z < μ - 2 * lam then (1 : ℝ) else 0
      by_cases h1 : |dispersion d (torusMom L k) - μ| ≤ lam
      · have h2 := abs_le.1 h1
        rw [if_pos h1, if_pos (by linarith [hl.2, h2.2]),
          if_neg (not_lt.2 (by linarith [hl.1, h2.1]))]
        norm_num
      · rw [if_neg h1]
        by_cases h3 : dispersion d z < μ - 2 * lam
        · rw [if_pos h3, if_pos (by linarith)]; norm_num
        · rw [if_neg h3]; split_ifs <;> norm_num)
  refine h.trans (le_of_eq ?_)
  exact integral_sub (ind_int d _) (ind_int d _)

private lemma grid_density (d L : ℕ) [NeZero L] {μ η : ℝ}
    (hL : 2 * (d : ℝ) * (2 * Real.pi / L) < η) :
    Nf d (μ - η) ≤ (((Finset.univ.filter fun k : Torus d L =>
      dispersion d (torusMom L k) < μ).card : ℝ) / ((L ^ d : ℕ) : ℝ)) ∧
    (((Finset.univ.filter fun k : Torus d L =>
      dispersion d (torusMom L k) < μ).card : ℝ) / ((L ^ d : ℕ) : ℝ)) ≤ Nf d (μ + η) := by
  rw [← Finset.sum_boole]
  constructor
  · have h := grid_le d L (fun k => -(if dispersion d (torusMom L k) < μ then (1 : ℝ) else 0))
      (fun t => -(if t < μ - η then (1 : ℝ) else 0)) (step_meas _).neg 1 (fun k => by
        show |-(if dispersion d k < μ - η then (1 : ℝ) else 0)| ≤ 1
        split_ifs <;> norm_num) (fun k z hz => by
        have hl := abs_le.1 (disp_lip hz)
        show -(if dispersion d (torusMom L k) < μ then (1 : ℝ) else 0) ≤
          -(if dispersion d z < μ - η then (1 : ℝ) else 0)
        by_cases h1 : dispersion d z < μ - η
        · rw [if_pos h1, if_pos (by linarith [hl.1])]
        · rw [if_neg h1]; split_ifs <;> norm_num)
    rw [Finset.sum_neg_distrib, neg_div, integral_neg] at h
    exact neg_le_neg_iff.1 h
  · exact grid_le d L (fun k => if dispersion d (torusMom L k) < μ then (1 : ℝ) else 0)
      (fun t => if t < μ + η then (1 : ℝ) else 0) (step_meas _) 1 (fun k => by
        show |if dispersion d k < μ + η then (1 : ℝ) else 0| ≤ 1
        split_ifs <;> norm_num) (fun k z hz => by
        have hl := abs_le.1 (disp_lip hz)
        show (if dispersion d (torusMom L k) < μ then (1 : ℝ) else 0) ≤
          if dispersion d z < μ + η then (1 : ℝ) else 0
        by_cases h1 : dispersion d (torusMom L k) < μ
        · rw [if_pos h1, if_pos (by linarith [hl.2])]
        · rw [if_neg h1]; split_ifs <;> norm_num)

private lemma pos_part_lip (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  have h := abs_max_sub_max_le_max 0 a 0 b
  rwa [sub_self, abs_zero, max_zero_abs'] at h

private lemma grid_pressure (d L : ℕ) [NeZero L] {μ η : ℝ}
    (hL : 2 * (d : ℝ) * (2 * Real.pi / L) < η) :
    |((∑ k : Torus d L, max 0 (μ - dispersion d (torusMom L k))) / ((L ^ d : ℕ) : ℝ)) -
      freePressureZero d μ| ≤ η := by
  have hc : Continuous fun x : TT d => max 0 (μ - nE d x) :=
    continuous_const.max (continuous_const.sub (nE_cont d))
  have hη : 0 < η := lt_of_le_of_lt (by have := Real.pi_pos; positivity) hL
  have hm : Measurable fun t : ℝ => max 0 (μ - t) :=
    (continuous_const.max (continuous_const.sub continuous_id)).measurable
  have hB : ∀ k : Fin d → ℝ, |max 0 (μ - dispersion d k)| ≤ |μ| + 2 * (d : ℝ) := fun k => by
    have h1 := abs_le.1 (disp_bound k)
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (by positivity) (by linarith [le_abs_self μ, h1.1])
  have hl : ∀ (k : Torus d L) (z : Fin d → ℝ),
      (∀ j, |z j - torusMom L k j| ≤ 2 * Real.pi / L) →
      |max 0 (μ - dispersion d (torusMom L k)) - max 0 (μ - dispersion d z)| ≤ η := by
    intro k z hz
    refine (pos_part_lip _ _).trans ?_
    rw [sub_sub_sub_cancel_left]
    exact (disp_lip hz).trans hL.le
  have hi := int_of_cont (ν := nuT d) hc
  have h1 := grid_le d L (fun k => max 0 (μ - dispersion d (torusMom L k)))
    (fun t => max 0 (μ - t) + η) (hm.add_const _) (|μ| + 2 * (d : ℝ) + η) (fun k =>
      (abs_add_le _ _).trans (add_le_add (hB k) (le_of_eq (abs_of_pos hη))))
    (fun k z hz => by
      show max 0 (μ - dispersion d (torusMom L k)) ≤ max 0 (μ - dispersion d z) + η
      linarith [(abs_le.1 (hl k z hz)).2])
  have h2 := grid_le d L (fun k => -max 0 (μ - dispersion d (torusMom L k)))
    (fun t => -max 0 (μ - t) + η) (hm.neg.add_const _) (|μ| + 2 * (d : ℝ) + η) (fun k =>
      (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact hB k)
        (le_of_eq (abs_of_pos hη))))
    (fun k z hz => by
      show -max 0 (μ - dispersion d (torusMom L k)) ≤ -max 0 (μ - dispersion d z) + η
      linarith [(abs_le.1 (hl k z hz)).1])
  have e1 : ∫ x, (max 0 (μ - nE d x) + η) ∂nuT d = freePressureZero d μ + η := by
    rw [integral_add hi (integrable_const _), freePressureZero_eq]; simp
  have e2 : ∫ x, (-max 0 (μ - nE d x) + η) ∂nuT d = -freePressureZero d μ + η := by
    have hi' : Integrable (fun x : TT d => -max 0 (μ - nE d x)) (nuT d) := hi.neg
    rw [integral_add hi' (integrable_const _), integral_neg, freePressureZero_eq]; simp
  rw [e1] at h1
  rw [e2, Finset.sum_neg_distrib, neg_div] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### Lemma 2.1: finite Fourier sums on the torus -/

private noncomputable def ch {d : ℕ} (n : Fin d → ℤ) (x : TT d) : ℂ := UnitAddTorus.mFourier n x

private lemma ch_cont {d : ℕ} (n : Fin d → ℤ) : Continuous (ch n) :=
  map_continuous (UnitAddTorus.mFourier n)

private lemma ch_add {d : ℕ} (m n : Fin d → ℤ) (x : TT d) : ch (m + n) x = ch m x * ch n x :=
  UnitAddTorus.mFourier_add

private lemma ch_neg {d : ℕ} (n : Fin d → ℤ) (x : TT d) : ch (-n) x = star (ch n x) :=
  UnitAddTorus.mFourier_neg

private lemma ch_single {d : ℕ} (j : Fin d) (x : TT d) :
    ch (Pi.single j 1) x = (fourier 1 (x j) : ℂ) :=
  UnitAddTorus.mFourier_single x j

private lemma ch_mul_star {d : ℕ} (n : Fin d → ℤ) (x : TT d) : ch n x * star (ch n x) = 1 := by
  rw [← ch_neg, ← ch_add, add_neg_cancel]
  unfold ch
  rw [UnitAddTorus.mFourier_zero]
  rfl

private lemma ch_translate {d : ℕ} (n : Fin d → ℤ) (x y : TT d) :
    ch n (x + y) = ch n x * ch n y := by
  show (∏ i, (fourier (n i) ((x + y) i) : ℂ)) =
    (∏ i, (fourier (n i) (x i) : ℂ)) * ∏ i, (fourier (n i) (y i) : ℂ)
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourier_apply, fourier_apply, fourier_apply, Pi.add_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul]

private lemma ch_int {d : ℕ} (n : Fin d → ℤ) :
    ∫ x, ch n x ∂nuT d = if n = 0 then (1 : ℂ) else 0 := by
  have h : ∫ x, ch n x ∂nuT d =
      ∏ i, ∫ t, (fourier (n i) t : ℂ) ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) :=
    integral_fintype_prod_eq_prod (𝕜 := ℂ)
      (μ := fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle))
      (fun i (t : UnitAddCircle) => (fourier (n i) t : ℂ))
  rw [h]
  split_ifs with h0
  · refine Finset.prod_eq_one fun i _ => ?_
    have h1 : (fun t : UnitAddCircle => (fourier (n i) t : ℂ)) = fun _ => 1 := by
      funext t
      rw [h0]
      exact fourier_zero
    rw [h1]
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
        (fourier_add_half_inv_index hi one_pos))

/-- Parseval for finite sums. -/
private lemma parseval {d : ℕ} {ι : Type*} [Fintype ι] (n : ι → Fin d → ℤ)
    (hn : Function.Injective n) (c : ι → ℂ) :
    ∫ x, ‖∑ i, c i * ch (n i) x‖ ^ 2 ∂nuT d = ∑ i, ‖c i‖ ^ 2 := by
  classical
  have h1 : ∀ x : TT d, ((‖∑ i, c i * ch (n i) x‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, (c i * star (c j)) * ch (n i + -n j) x := by
    intro x
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [ch_add, ch_neg, map_mul]
    show c i * ch (n i) x * (star (c j) * star (ch (n j) x)) = _
    ring
  have h2 : ∀ i j, Integrable (fun x : TT d => (c i * star (c j)) * ch (n i + -n j) x) (nuT d) :=
    fun i j => int_of_cont (continuous_const.mul (ch_cont _))
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h2 i j]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => h2 i j]
  rw [Finset.sum_eq_single i]
  · rw [integral_const_mul, add_neg_cancel, ch_int, if_pos rfl, mul_one, Complex.ofReal_pow]
    exact Complex.mul_conj' (c i)
  · intro j _ hj
    rw [integral_const_mul, ch_int, if_neg, mul_zero]
    intro h
    exact hj (hn (add_neg_eq_zero.1 h)).symm
  · intro h; exact absurd (Finset.mem_univ i) h

/-! ### Quadratic forms -/

/-- The plane wave restricted to `S`. -/
private noncomputable def pw {d : ℕ} (S : Finset (Lattice d)) (k : TT d) : S → ℂ :=
  fun x => ch x.1 k

private noncomputable def BB {d : ℕ} {S : Finset (Lattice d)} (A : Matrix S S ℂ) (k' k : TT d) : ℂ :=
  star (pw S k') ⬝ᵥ (A *ᵥ pw S k)

private lemma pw_cont {d : ℕ} (S : Finset (Lattice d)) : Continuous (pw S) :=
  continuous_pi fun x => ch_cont x.1

private lemma BB_cont {d : ℕ} {S : Finset (Lattice d)} (A : Matrix S S ℂ) :
    Continuous fun p : TT d × TT d => BB A p.1 p.2 :=
  Continuous.dotProduct ((pw_cont S).comp continuous_fst).star
    (continuous_const.matrix_mulVec ((pw_cont S).comp continuous_snd))

private lemma BB_cont_shift {d : ℕ} {S : Finset (Lattice d)} (A : Matrix S S ℂ) :
    Continuous fun p : TT d × TT d => BB A p.2 (p.1 + p.2) :=
  Continuous.dotProduct ((pw_cont S).comp continuous_snd).star
    (continuous_const.matrix_mulVec ((pw_cont S).comp (continuous_fst.add continuous_snd)))

private lemma BB_cont_swap {d : ℕ} {S : Finset (Lattice d)} (A : Matrix S S ℂ) :
    Continuous fun p : TT d × TT d => BB A p.2 p.1 :=
  Continuous.dotProduct ((pw_cont S).comp continuous_snd).star
    (continuous_const.matrix_mulVec ((pw_cont S).comp continuous_fst))

private lemma BB_sum {d : ℕ} {S : Finset (Lattice d)} (A : Matrix S S ℂ) (k' k : TT d) :
    BB A k' k = ∑ x : S, ∑ y : S, A x y * (star (ch x.1 k') * ch y.1 k) := by
  show ∑ x : S, star (ch x.1 k') * ∑ y : S, A x y * ch y.1 k = _
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

private lemma BB_add {d : ℕ} {S : Finset (Lattice d)} (A B : Matrix S S ℂ) (k' k : TT d) :
    BB (A + B) k' k = BB A k' k + BB B k' k := by
  unfold BB
  rw [Matrix.add_mulVec, dotProduct_add]

/-- `0 ≤ A ≤ 1` implies `A² ≤ A`, as a statement on vectors. -/
private lemma contr {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hA1 : (1 - A).PosSemidef) (w : ι → ℂ) :
    ∑ y, ‖(A *ᵥ w) y‖ ^ 2 ≤ (star w ⬝ᵥ (A *ᵥ w)).re := by
  have hh : Aᴴ = A := hA.isHermitian
  have hh1 : (1 - A)ᴴ = 1 - A := hA1.isHermitian
  have h1 := hA1.mul_mul_conjTranspose_same A
  have h2 := hA.mul_mul_conjTranspose_same (1 - A)
  rw [hh] at h1
  rw [hh1] at h2
  have h3 : (A - A * A).PosSemidef := by
    have e : A - A * A = A * (1 - A) * A + (1 - A) * A * (1 - A) := by noncomm_ring
    rw [e]; exact h1.add h2
  have h4 := (Complex.le_def.1 (h3.dotProduct_mulVec_nonneg w)).1
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Complex.zero_re] at h4
  have h5 : star w ⬝ᵥ ((A * A) *ᵥ w) = ((∑ y, ‖(A *ᵥ w) y‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have h6 : star w ᵥ* A = star (A *ᵥ w) := by rw [Matrix.star_mulVec, hh]
    rw [h6, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.ofReal_pow]
    exact Complex.conj_mul' ((A *ᵥ w) y)
  rw [h5, Complex.ofReal_re] at h4
  linarith

private lemma BB_herm {d : ℕ} {S : Finset (Lattice d)} {A : Matrix S S ℂ} (hA : A.PosSemidef)
    (k' k : TT d) : BB A k' k = star (A *ᵥ pw S k') ⬝ᵥ pw S k := by
  unfold BB
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, hA.isHermitian]

private lemma BB_right {d : ℕ} {S : Finset (Lattice d)} {A : Matrix S S ℂ} (hA : A.PosSemidef)
    (hA1 : (1 - A).PosSemidef) (k' : TT d) :
    ∫ k, ‖BB A k' k‖ ^ 2 ∂nuT d ≤ (BB A k' k').re := by
  have h := parseval (d := d) (fun x : S => x.1) Subtype.val_injective
    (fun x => star ((A *ᵥ pw S k') x))
  have h1 : ∀ k, BB A k' k = ∑ x : S, star ((A *ᵥ pw S k') x) * ch x.1 k := fun k => BB_herm hA k' k
  simp only [h1]
  rw [h]
  simp only [norm_star]
  rw [← h1]
  exact contr hA hA1 _

private lemma BB_left {d : ℕ} {S : Finset (Lattice d)} {A : Matrix S S ℂ} (hA : A.PosSemidef)
    (hA1 : (1 - A).PosSemidef) (k : TT d) :
    ∫ k', ‖BB A k' k‖ ^ 2 ∂nuT d ≤ (BB A k k).re := by
  have h1 : ∀ k', ‖BB A k' k‖ = ‖BB A k k'‖ := fun k' => by
    rw [BB_herm hA k k']
    unfold BB
    rw [Matrix.star_dotProduct, norm_star]
  simp only [h1]
  exact BB_right hA hA1 k

private lemma BB_nonneg {d : ℕ} {S : Finset (Lattice d)} {A : Matrix S S ℂ} (hA : A.PosSemidef)
    (k : TT d) : 0 ≤ (BB A k k).re :=
  (Complex.le_def.1 (hA.dotProduct_mulVec_nonneg (pw S k))).1

/-- The Fourier sum of `D`. -/
private noncomputable def fD {d : ℕ} (S : Finset (Lattice d)) (D : Lattice d → ℝ) (q : TT d) : ℂ :=
  ∑ x : S, (D x.1 : ℂ) * ch x.1 q

private lemma fD_cont {d : ℕ} (S : Finset (Lattice d)) (D : Lattice d → ℝ) :
    Continuous (fD S D) :=
  continuous_finsetSum _ fun x _ => continuous_const.mul (ch_cont _)

private lemma BB_diag {d : ℕ} (S : Finset (Lattice d)) (D : Lattice d → ℝ) (q k : TT d) :
    BB (Matrix.diagonal fun x : S => (D x.1 : ℂ)) k (q + k) = fD S D q := by
  show ∑ x : S, star (ch x.1 k) *
    ((Matrix.diagonal fun x : S => (D x.1 : ℂ)) *ᵥ pw S (q + k)) x = _
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mulVec_diagonal]
  show star (ch x.1 k) * ((D x.1 : ℂ) * ch x.1 (q + k)) = _
  rw [ch_translate]
  calc star (ch x.1 k) * ((D x.1 : ℂ) * (ch x.1 q * ch x.1 k))
      = (D x.1 : ℂ) * ch x.1 q * (ch x.1 k * star (ch x.1 k)) := by ring
    _ = (D x.1 : ℂ) * ch x.1 q := by rw [ch_mul_star, mul_one]

private lemma BB_diag_self {d : ℕ} (S : Finset (Lattice d)) (D : Lattice d → ℝ) (k : TT d) :
    (BB (Matrix.diagonal fun x : S => (D x.1 : ℂ)) k k).re = ∑ x ∈ S, D x := by
  have h := BB_diag S D 0 k
  rw [zero_add] at h
  have h1 : fD S D 0 = ((∑ x ∈ S, D x : ℝ) : ℂ) := by
    unfold fD
    rw [Complex.ofReal_sum, ← Finset.sum_coe_sort S fun x => ((D x : ℝ) : ℂ)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h2 : ch x.1 (0 : TT d) = 1 := by
      show (∏ i, (fourier (x.1 i) ((0 : TT d) i) : ℂ)) = 1
      exact Finset.prod_eq_one fun i _ => fourier_eval_zero _
    rw [h2, mul_one]
  rw [h, h1, Complex.ofReal_re]

/-! ### The energy identity -/

private lemma BB_moment {d : ℕ} {S : Finset (Lattice d)} (A : Matrix S S ℂ) (n : Fin d → ℤ) :
    ∫ k, ch n k * BB A k k ∂nuT d =
      ∑ x : S, ∑ y : S, if x.1 = n + y.1 then A x y else 0 := by
  have h1 : ∀ k : TT d, ch n k * BB A k k =
      ∑ x : S, ∑ y : S, A x y * ch (n + y.1 + -x.1) k := by
    intro k
    rw [BB_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ch_add, ch_add, ch_neg]
    ring
  have h2 : ∀ x y : S, Integrable (fun k : TT d => A x y * ch (n + y.1 + -x.1) k) (nuT d) :=
    fun x y => int_of_cont (continuous_const.mul (ch_cont _))
  simp only [h1]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => h2 x y]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => h2 x y]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, ch_int]
  by_cases h : x.1 = n + y.1
  · rw [if_pos h, if_pos (by rw [← h, add_neg_cancel]), mul_one]
  · rw [if_neg h, if_neg (fun h3 => h (add_neg_eq_zero.1 h3).symm), mul_zero]

private lemma adj_count {d : ℕ} (x y : Lattice d) :
    ∑ j : Fin d, ((if x = Pi.single j 1 + y then (1 : ℂ) else 0) +
      if x = -Pi.single j 1 + y then (1 : ℂ) else 0) = if latticeAdj y x then 1 else 0 := by
  by_cases hp : ∃ j : Fin d, x = Pi.single j 1 + y
  · obtain ⟨j0, rfl⟩ := hp
    have h1 : ∀ j : Fin d, (Pi.single j0 1 + y = Pi.single j 1 + y) ↔ j = j0 := by
      intro j
      constructor
      · intro h
        by_contra hne
        have h2 := congrFun h j0
        simp [Pi.single_apply, Ne.symm hne] at h2
      · rintro rfl; rfl
    have h2 : ∀ j : Fin d, ¬ (Pi.single j0 1 + y = -Pi.single j 1 + y) := by
      intro j h
      have h3 := congrFun h j0
      simp only [Pi.add_apply, Pi.neg_apply, Pi.single_apply, if_true] at h3
      split_ifs at h3 <;> omega
    have h3 : latticeAdj y (Pi.single j0 1 + y) :=
      ⟨j0, fun i hi => by simp [Pi.single_apply, hi], Or.inl (by simp [add_comm])⟩
    simp [h1, h2, h3]
  · by_cases hm : ∃ j : Fin d, x = -Pi.single j 1 + y
    · obtain ⟨j0, rfl⟩ := hm
      have h1 : ∀ j : Fin d, (-Pi.single j0 1 + y = -Pi.single j 1 + y) ↔ j = j0 := by
        intro j
        constructor
        · intro h
          by_contra hne
          have h2 := congrFun h j0
          simp [Pi.single_apply, Ne.symm hne] at h2
        · rintro rfl; rfl
      have h2 : ∀ j : Fin d, ¬ (-Pi.single j0 1 + y = Pi.single j 1 + y) :=
        fun j h => hp ⟨j, h⟩
      have h3 : latticeAdj y (-Pi.single j0 1 + y) :=
        ⟨j0, fun i hi => by simp [Pi.single_apply, hi], Or.inr (by simp)⟩
      simp [h1, h2, h3]
    · have h3 : ¬ latticeAdj y x := by
        rintro ⟨j, hj, h | h⟩
        · refine hp ⟨j, funext fun i => ?_⟩
          by_cases hi : i = j
          · subst hi; simp only [Pi.add_apply, Pi.single_eq_same]; omega
          · simp only [Pi.add_apply, Pi.single_eq_of_ne hi, zero_add]; exact (hj i hi).symm
        · refine hm ⟨j, funext fun i => ?_⟩
          by_cases hi : i = j
          · subst hi; simp only [Pi.add_apply, Pi.neg_apply, Pi.single_eq_same]; omega
          · simp only [Pi.add_apply, Pi.neg_apply, Pi.single_eq_of_ne hi, neg_zero, zero_add]
            exact (hj i hi).symm
      rw [if_neg h3]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg fun h => hp ⟨j, h⟩, if_neg fun h => hm ⟨j, h⟩, add_zero]

private lemma nE_ch {d : ℕ} (k : TT d) :
    ((nE d k : ℝ) : ℂ) = -∑ j : Fin d, (ch (Pi.single j 1) k + ch (-Pi.single j 1) k) := by
  have h : ∀ j : Fin d, ch (Pi.single j 1) k + ch (-Pi.single j 1) k =
      2 * (((fourier 1 (k j) : ℂ).re : ℝ) : ℂ) := fun j => by
    rw [ch_neg, ch_single]
    have h1 := Complex.add_conj (fourier 1 (k j) : ℂ)
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at h1
    exact h1
  simp only [h]
  unfold nE
  rw [← Finset.mul_sum]
  push_cast
  ring

private lemma BB_diag_cont {d : ℕ} {S : Finset (Lattice d)} (A : Matrix S S ℂ) :
    Continuous fun k : TT d => BB A k k :=
  Continuous.dotProduct (pw_cont S).star (continuous_const.matrix_mulVec (pw_cont S))

private lemma hop_identity {d : ℕ} (μ : ℝ) (S : Finset (Lattice d)) (G : Matrix S S ℂ) :
    ∫ k, (nE d k - μ) * (BB G k k).re ∂nuT d = latticeHopTrace μ S G := by
  have hB := BB_diag_cont G
  have h1 : ∫ k, ((nE d k : ℝ) : ℂ) * BB G k k ∂nuT d =
      ∑ x : S, ∑ y : S, (if latticeAdj x.1 y.1 then (-1 : ℂ) else 0) * G y x := by
    have e1 : ∀ k : TT d, ((nE d k : ℝ) : ℂ) * BB G k k =
        -∑ j : Fin d, (ch (Pi.single j 1) k * BB G k k + ch (-Pi.single j 1) k * BB G k k) := by
      intro k
      rw [nE_ch, neg_mul, Finset.sum_mul]
      simp only [add_mul]
    have i1 : ∀ n : Fin d → ℤ, Integrable (fun k : TT d => ch n k * BB G k k) (nuT d) :=
      fun n => int_of_cont ((ch_cont n).mul hB)
    simp only [e1]
    have i5 : ∀ j ∈ (Finset.univ : Finset (Fin d)), Integrable (fun k : TT d =>
        ch (Pi.single j 1) k * BB G k k + ch (-Pi.single j 1) k * BB G k k) (nuT d) :=
      fun j _ => (i1 _).add (i1 _)
    rw [integral_neg, integral_finsetSum _ i5]
    have e2 : ∀ j : Fin d, ∫ k, (ch (Pi.single j 1) k * BB G k k +
        ch (-Pi.single j 1) k * BB G k k) ∂nuT d = ∑ y : S, ∑ x : S,
        ((if y.1 = Pi.single j 1 + x.1 then (1 : ℂ) else 0) +
          if y.1 = -Pi.single j 1 + x.1 then (1 : ℂ) else 0) * G y x := by
      intro j
      rw [integral_add (i1 _) (i1 _), BB_moment, BB_moment, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [add_mul, ite_mul, ite_mul, one_mul, zero_mul]
    simp only [e2]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib, Finset.sum_comm (s := (Finset.univ : Finset S))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, adj_count]
    split_ifs <;> ring
  have h2 : ∫ k, BB G k k ∂nuT d = G.trace := by
    have h := BB_moment G 0
    have e : ∀ k : TT d, ch (0 : Fin d → ℤ) k = 1 := fun k => by
      unfold ch; rw [UnitAddTorus.mFourier_zero]; rfl
    simp only [e, one_mul, zero_add] at h
    rw [h]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · rw [if_pos rfl]; rfl
    · intro y _ hy
      rw [if_neg fun h => hy (Subtype.ext h).symm]
    · intro h; exact absurd (Finset.mem_univ x) h
  have i2 : Integrable (fun k : TT d => ((nE d k : ℝ) : ℂ) * BB G k k) (nuT d) :=
    int_of_cont ((Complex.continuous_ofReal.comp (nE_cont d)).mul hB)
  have i3 : Integrable (fun k : TT d => (μ : ℂ) * BB G k k) (nuT d) :=
    int_of_cont (continuous_const.mul hB)
  have h3 : ∫ k, (((nE d k : ℝ) : ℂ) * BB G k k - (μ : ℂ) * BB G k k) ∂nuT d =
      (∑ x : S, ∑ y : S, (if latticeAdj x.1 y.1 then (-1 : ℂ) else 0) * G y x) -
        (μ : ℂ) * G.trace := by
    rw [integral_sub i2 i3, h1, integral_const_mul, h2]
  have h4 : ∀ k : TT d, (nE d k - μ) * (BB G k k).re =
      Complex.reCLM (((nE d k : ℝ) : ℂ) * BB G k k - (μ : ℂ) * BB G k k) := by
    intro k
    rw [← sub_mul, ← Complex.ofReal_sub]
    exact (Complex.re_ofReal_mul _ _).symm
  simp only [h4]
  have i4 : Integrable (fun k : TT d =>
      ((nE d k : ℝ) : ℂ) * BB G k k - (μ : ℂ) * BB G k k) (nuT d) := i2.sub i3
  rw [ContinuousLinearMap.integral_comp_comm Complex.reCLM i4, h3]
  rw [Complex.reCLM_apply]
  unfold latticeHopTrace
  rw [Complex.sub_re, Complex.re_ofReal_mul]

private lemma energy_identity {d : ℕ} (μ : ℝ) (S : Finset (Lattice d)) (D : Lattice d → ℝ)
    (G : Matrix S S ℂ) :
    (∫ k, max 0 (nE d k - μ) * (BB G k k).re ∂nuT d) +
      ∫ k, max 0 (μ - nE d k) *
        (BB (Matrix.diagonal (fun x : S => (D x.1 : ℂ)) - G) k k).re ∂nuT d =
      latticeHopTrace μ S G + freePressureZero d μ * ∑ x ∈ S, D x := by
  have c1 : Continuous fun k : TT d => max 0 (nE d k - μ) :=
    continuous_const.max ((nE_cont d).sub continuous_const)
  have c2 : Continuous fun k : TT d => max 0 (μ - nE d k) :=
    continuous_const.max (continuous_const.sub (nE_cont d))
  have cB : ∀ A : Matrix S S ℂ, Continuous fun k : TT d => (BB A k k).re := fun A =>
    Complex.continuous_re.comp (BB_diag_cont A)
  have i1 : Integrable (fun k : TT d => max 0 (nE d k - μ) * (BB G k k).re) (nuT d) :=
    int_of_cont (c1.mul (cB G))
  have i2 : Integrable (fun k : TT d => max 0 (μ - nE d k) *
      (BB (Matrix.diagonal (fun x : S => (D x.1 : ℂ)) - G) k k).re) (nuT d) :=
    int_of_cont (c2.mul (cB _))
  have i3 : Integrable (fun k : TT d => (nE d k - μ) * (BB G k k).re) (nuT d) :=
    int_of_cont (((nE_cont d).sub continuous_const).mul (cB G))
  have i4 : Integrable (fun k : TT d => max 0 (μ - nE d k) * ∑ x ∈ S, D x) (nuT d) :=
    int_of_cont (c2.mul continuous_const)
  rw [← hop_identity, freePressureZero_eq, ← integral_mul_const,
    ← integral_add i1 i2, ← integral_add i3 i4]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  have h1 : (BB G k k).re + (BB (Matrix.diagonal (fun x : S => (D x.1 : ℂ)) - G) k k).re =
      ∑ x ∈ S, D x := by
    rw [← Complex.add_re, ← BB_add, add_sub_cancel, BB_diag_self]
  have h2 : max 0 (nE d k - μ) - max 0 (μ - nE d k) = nE d k - μ := by
    rcases le_total (nE d k) μ with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  show max 0 (nE d k - μ) * (BB G k k).re + max 0 (μ - nE d k) *
      (BB (Matrix.diagonal (fun x : S => (D x.1 : ℂ)) - G) k k).re =
    (nE d k - μ) * (BB G k k).re + max 0 (μ - nE d k) * ∑ x ∈ S, D x
  rw [← h1]
  linear_combination (BB G k k).re * h2

/-! ### The multiplier bound for the energy -/

private noncomputable def mult (d : ℕ) (μ : ℝ) (q : TT d) : ℝ :=
  ∫ k, min (max 0 (μ - nE d (q + k))) (max 0 (nE d k - μ)) ∂nuT d

private lemma mult_cont2 (d : ℕ) (μ : ℝ) : Continuous fun p : TT d × TT d =>
    min (max 0 (μ - nE d (p.1 + p.2))) (max 0 (nE d p.2 - μ)) :=
  (continuous_const.max (continuous_const.sub
    ((nE_cont d).comp (continuous_fst.add continuous_snd)))).min
    (continuous_const.max (((nE_cont d).comp continuous_snd).sub continuous_const))

set_option maxHeartbeats 1600000 in
private lemma energy_lower {d : ℕ} (μ : ℝ) (S : Finset (Lattice d)) (D : Lattice d → ℝ)
    (hD : ∀ x, D x ∈ Set.Icc (0 : ℝ) 1) (G : Matrix S S ℂ) (hG : G.PosSemidef)
    (hH : (Matrix.diagonal (fun x : S => (D x.1 : ℂ)) - G).PosSemidef) :
    ∫ q, ‖fD S D q‖ ^ 2 * mult d μ q ∂nuT d ≤
      2 * (latticeHopTrace μ S G + freePressureZero d μ * ∑ x ∈ S, D x) := by
  set H : Matrix S S ℂ := Matrix.diagonal (fun x : S => (D x.1 : ℂ)) - G with hHdef
  have hdiag : (1 - Matrix.diagonal (fun x : S => (D x.1 : ℂ))).PosSemidef := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    refine Matrix.PosSemidef.diagonal fun x => ?_
    show (0 : ℂ) ≤ 1 - (D x.1 : ℂ)
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.zero_le_real.2 (sub_nonneg.2 (hD x.1).2)
  have hG1 : (1 - G).PosSemidef := by
    have e : 1 - G = (1 - Matrix.diagonal (fun x : S => (D x.1 : ℂ))) + H := by
      rw [hHdef]; abel
    rw [e]; exact hdiag.add hH
  have hH1 : (1 - H).PosSemidef := by
    have e : 1 - H = (1 - Matrix.diagonal (fun x : S => (D x.1 : ℂ))) + G := by
      rw [hHdef]; abel
    rw [e]; exact hdiag.add hG
  have c1 : Continuous fun k : TT d => max 0 (nE d k - μ) :=
    continuous_const.max ((nE_cont d).sub continuous_const)
  have c2 : Continuous fun k : TT d => max 0 (μ - nE d k) :=
    continuous_const.max (continuous_const.sub (nE_cont d))
  have cN : ∀ A : Matrix S S ℂ, Continuous fun p : TT d × TT d =>
      ‖BB A p.2 (p.1 + p.2)‖ ^ 2 := fun A => (BB_cont_shift A).norm.pow 2
  have cW : ∀ A : Matrix S S ℂ, Continuous fun p : TT d × TT d =>
      ‖BB A p.2 p.1‖ ^ 2 := fun A => (BB_cont_swap A).norm.pow 2
  -- the two majorants
  have cF1 : Continuous fun p : TT d × TT d =>
      max 0 (nE d p.2 - μ) * ‖BB G p.2 (p.1 + p.2)‖ ^ 2 :=
    (c1.comp continuous_snd).mul (cN G)
  have cF2 : Continuous fun p : TT d × TT d =>
      max 0 (μ - nE d (p.1 + p.2)) * ‖BB H p.2 (p.1 + p.2)‖ ^ 2 :=
    (c2.comp (continuous_fst.add continuous_snd)).mul (cN H)
  have cF : Continuous fun p : TT d × TT d => ‖fD S D p.1‖ ^ 2 *
      min (max 0 (μ - nE d (p.1 + p.2))) (max 0 (nE d p.2 - μ)) :=
    (((fD_cont S D).comp continuous_fst).norm.pow 2).mul (mult_cont2 d μ)
  have iF := int_of_cont (ν := (nuT d).prod (nuT d)) cF
  have iF1 := int_of_cont (ν := (nuT d).prod (nuT d)) cF1
  have iF2 := int_of_cont (ν := (nuT d).prod (nuT d)) cF2
  have pt : ∀ p : TT d × TT d, ‖fD S D p.1‖ ^ 2 *
      min (max 0 (μ - nE d (p.1 + p.2))) (max 0 (nE d p.2 - μ)) ≤
      2 * (max 0 (nE d p.2 - μ) * ‖BB G p.2 (p.1 + p.2)‖ ^ 2) +
      2 * (max 0 (μ - nE d (p.1 + p.2)) * ‖BB H p.2 (p.1 + p.2)‖ ^ 2) := by
    rintro ⟨q, k⟩
    show ‖fD S D q‖ ^ 2 * min (max 0 (μ - nE d (q + k))) (max 0 (nE d k - μ)) ≤
      2 * (max 0 (nE d k - μ) * ‖BB G k (q + k)‖ ^ 2) +
      2 * (max 0 (μ - nE d (q + k)) * ‖BB H k (q + k)‖ ^ 2)
    have e : fD S D q = BB G k (q + k) + BB H k (q + k) := by
      rw [← BB_add, hHdef, add_sub_cancel, BB_diag]
    have h1 : ‖fD S D q‖ ≤ ‖BB G k (q + k)‖ + ‖BB H k (q + k)‖ := by
      rw [e]; exact norm_add_le _ _
    set a := ‖BB G k (q + k)‖
    set b := ‖BB H k (q + k)‖
    have h2 : ‖fD S D q‖ ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
      have h3 : ‖fD S D q‖ ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (a - b)]
    set u := max 0 (μ - nE d (q + k))
    set v := max 0 (nE d k - μ)
    have hm0 : 0 ≤ min u v := le_min (le_max_left _ _) (le_max_left _ _)
    calc ‖fD S D q‖ ^ 2 * min u v ≤ (2 * a ^ 2 + 2 * b ^ 2) * min u v :=
          mul_le_mul_of_nonneg_right h2 hm0
      _ = 2 * (min u v * a ^ 2) + 2 * (min u v * b ^ 2) := by ring
      _ ≤ 2 * (v * a ^ 2) + 2 * (u * b ^ 2) := by
          have h4 := mul_le_mul_of_nonneg_right (min_le_right u v) (sq_nonneg a)
          have h5 := mul_le_mul_of_nonneg_right (min_le_left u v) (sq_nonneg b)
          linarith
  have s0 : ∫ q, ‖fD S D q‖ ^ 2 * mult d μ q ∂nuT d =
      ∫ p, ‖fD S D p.1‖ ^ 2 * min (max 0 (μ - nE d (p.1 + p.2))) (max 0 (nE d p.2 - μ))
        ∂((nuT d).prod (nuT d)) := by
    rw [integral_prod _ iF]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    show ‖fD S D q‖ ^ 2 * mult d μ q = ∫ k, ‖fD S D q‖ ^ 2 *
      min (max 0 (μ - nE d (q + k))) (max 0 (nE d k - μ)) ∂nuT d
    exact (integral_const_mul (‖fD S D q‖ ^ 2) (fun k : TT d =>
      min (max 0 (μ - nE d (q + k))) (max 0 (nE d k - μ)))).symm
  have s1 : ∫ p, max 0 (nE d p.2 - μ) * ‖BB G p.2 (p.1 + p.2)‖ ^ 2 ∂((nuT d).prod (nuT d)) ≤
      ∫ k, max 0 (nE d k - μ) * (BB G k k).re ∂nuT d := by
    rw [integral_prod_symm _ iF1]
    refine integral_mono iF1.integral_prod_right
      (int_of_cont (c1.mul (Complex.continuous_re.comp (BB_diag_cont G)))) fun k => ?_
    show ∫ q, max 0 (nE d k - μ) * ‖BB G k (q + k)‖ ^ 2 ∂nuT d ≤ _
    rw [integral_const_mul, integral_add_right_eq_self (fun q => ‖BB G k q‖ ^ 2) k]
    exact mul_le_mul_of_nonneg_left (BB_right hG hG1 k) (le_max_left _ _)
  have cF3 : Continuous fun p : TT d × TT d =>
      max 0 (μ - nE d p.1) * ‖BB H p.2 p.1‖ ^ 2 :=
    (c2.comp continuous_fst).mul (cW H)
  have iF3 := int_of_cont (ν := (nuT d).prod (nuT d)) cF3
  have s2 : ∫ p, max 0 (μ - nE d (p.1 + p.2)) * ‖BB H p.2 (p.1 + p.2)‖ ^ 2
      ∂((nuT d).prod (nuT d)) ≤ ∫ k, max 0 (μ - nE d k) * (BB H k k).re ∂nuT d := by
    have e1 : ∫ p, max 0 (μ - nE d (p.1 + p.2)) * ‖BB H p.2 (p.1 + p.2)‖ ^ 2
        ∂((nuT d).prod (nuT d)) = ∫ p, max 0 (μ - nE d p.1) * ‖BB H p.2 p.1‖ ^ 2
          ∂((nuT d).prod (nuT d)) := by
      rw [integral_prod_symm _ iF2, integral_prod_symm _ iF3]
      refine integral_congr_ae (ae_of_all _ fun k => ?_)
      exact integral_add_right_eq_self
        (fun q => max 0 (μ - nE d q) * ‖BB H k q‖ ^ 2) k
    rw [e1, integral_prod _ iF3]
    refine integral_mono iF3.integral_prod_left
      (int_of_cont (c2.mul (Complex.continuous_re.comp (BB_diag_cont H)))) fun q => ?_
    show ∫ k, max 0 (μ - nE d q) * ‖BB H k q‖ ^ 2 ∂nuT d ≤ _
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (BB_left hH hH1 q) (le_max_left _ _)
  have e0 := energy_identity μ S D G
  rw [← hHdef] at e0
  have iG1 : Integrable (fun p : TT d × TT d =>
      2 * (max 0 (nE d p.2 - μ) * ‖BB G p.2 (p.1 + p.2)‖ ^ 2)) ((nuT d).prod (nuT d)) :=
    iF1.const_mul 2
  have iG2 : Integrable (fun p : TT d × TT d =>
      2 * (max 0 (μ - nE d (p.1 + p.2)) * ‖BB H p.2 (p.1 + p.2)‖ ^ 2))
      ((nuT d).prod (nuT d)) :=
    iF2.const_mul 2
  rw [s0]
  refine (integral_mono iF (iG1.add iG2) pt).trans ?_
  have s3 : ∫ p, (2 * (max 0 (nE d p.2 - μ) * ‖BB G p.2 (p.1 + p.2)‖ ^ 2) +
      2 * (max 0 (μ - nE d (p.1 + p.2)) * ‖BB H p.2 (p.1 + p.2)‖ ^ 2))
      ∂((nuT d).prod (nuT d)) =
      2 * (∫ p, max 0 (nE d p.2 - μ) * ‖BB G p.2 (p.1 + p.2)‖ ^ 2 ∂((nuT d).prod (nuT d))) +
      2 * ∫ p, max 0 (μ - nE d (p.1 + p.2)) * ‖BB H p.2 (p.1 + p.2)‖ ^ 2
        ∂((nuT d).prod (nuT d)) := by
    rw [integral_add iG1 iG2, integral_const_mul, integral_const_mul]
  refine (le_of_eq s3).trans ?_
  linarith

/-! ### The gradient -/

private lemma sum_biUnion_le' {α ι : Type*} [DecidableEq α] [DecidableEq ι] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h1 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

private lemma shift_bound {d : ℕ} (S : Finset (Lattice d)) (D : Lattice d → ℝ)
    (hS : ∀ x, x ∉ S → D x = 0) (a : Lattice d) (T : Finset (Lattice d)) :
    ∑ x ∈ T, (D x - D (x - a)) ^ 2 ≤ ∫ q, ‖fD S D q‖ ^ 2 * ‖ch a q - 1‖ ^ 2 ∂nuT d := by
  obtain ⟨U, hUT, hUS, hUI⟩ : ∃ U : Finset (Lattice d), T ⊆ U ∧ S ⊆ U ∧
      S.image (fun x => x + a) ⊆ U :=
    ⟨T ∪ (S ∪ S.image fun x => x + a), Finset.subset_union_left,
      Finset.subset_union_left.trans Finset.subset_union_right,
      Finset.subset_union_right.trans Finset.subset_union_right⟩
  have e0 : ∀ q, fD S D q = ∑ z ∈ S, (D z : ℂ) * ch z q := fun q =>
    Finset.sum_coe_sort S fun z => (D z : ℂ) * ch z q
  have hU : ∀ q, fD S D q * (1 - ch a q) =
      ∑ z : U, ((D z.1 - D (z.1 - a) : ℝ) : ℂ) * ch z.1 q := by
    intro q
    have e1 : fD S D q = ∑ z ∈ U, (D z : ℂ) * ch z q := by
      rw [e0]
      refine Finset.sum_subset hUS fun z _ hz => ?_
      rw [hS z hz, Complex.ofReal_zero, zero_mul]
    have e2 : fD S D q * ch a q = ∑ z ∈ U, (D (z - a) : ℂ) * ch z q := by
      have e3 : fD S D q * ch a q =
          ∑ z ∈ S.image (fun x => x + a), (D (z - a) : ℂ) * ch z q := by
        rw [e0, Finset.sum_mul, Finset.sum_image fun x _ y _ h => add_right_cancel h]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [add_sub_cancel_right, ch_add, mul_assoc]
      rw [e3]
      refine Finset.sum_subset hUI fun z _ hz => ?_
      have h : z - a ∉ S := fun h => hz (Finset.mem_image.2 ⟨z - a, h, sub_add_cancel z a⟩)
      rw [hS _ h, Complex.ofReal_zero, zero_mul]
    rw [mul_sub, mul_one, e2, e1, ← Finset.sum_sub_distrib,
      Finset.sum_coe_sort U fun z => ((D z - D (z - a) : ℝ) : ℂ) * ch z q]
    refine Finset.sum_congr rfl fun z _ => ?_
    push_cast
    ring
  have hP := parseval (fun z : U => z.1) Subtype.val_injective
    (fun z => ((D z.1 - D (z.1 - a) : ℝ) : ℂ))
  have e4 : ∀ q, ‖fD S D q‖ ^ 2 * ‖ch a q - 1‖ ^ 2 =
      ‖∑ z : U, ((D z.1 - D (z.1 - a) : ℝ) : ℂ) * ch z.1 q‖ ^ 2 := fun q => by
    rw [← hU, norm_mul, mul_pow, norm_sub_rev (1 : ℂ)]
  simp only [e4]
  rw [hP]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hUT fun x _ _ => sq_nonneg _).trans (le_of_eq ?_)
  rw [← Finset.sum_coe_sort U fun z => (D z - D (z - a)) ^ 2]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

private noncomputable def wt {d : ℕ} (q : TT d) : ℝ :=
  ∑ j : Fin d, ‖(fourier 1 (q j) : ℂ) - 1‖ ^ 2

private lemma wt_cont (d : ℕ) : Continuous (wt : TT d → ℝ) := by
  refine continuous_finsetSum _ fun j _ => ?_
  exact ((((map_continuous (fourier (T := (1 : ℝ)) 1)).comp (continuous_apply j)).sub
    continuous_const).norm).pow 2

private lemma grad_bound {d : ℕ} (S : Finset (Lattice d)) (D : Lattice d → ℝ)
    (hS : ∀ x, x ∉ S → D x = 0) :
    latticeGradSq S D ≤ ∫ q, ‖fD S D q‖ ^ 2 * wt q ∂nuT d := by
  have h1 : ∀ x : Lattice d, ∑ y ∈ latticeNeighbors x, (D x - D y) ^ 2 ≤
      ∑ j : Fin d, ((D x - D (x - -Pi.single j 1)) ^ 2 + (D x - D (x - Pi.single j 1)) ^ 2) := by
    intro x
    unfold latticeNeighbors
    refine (sum_biUnion_le' _ _ _ fun y => sq_nonneg _).trans
      (Finset.sum_le_sum fun j _ => le_of_eq ?_)
    have u1 : Function.update x j (x j + 1) = x - -Pi.single j 1 := by
      funext i
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    have u2 : Function.update x j (x j - 1) = x - Pi.single j 1 := by
      funext i
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    have hne : Function.update x j (x j + 1) ≠ Function.update x j (x j - 1) := by
      intro h
      have h2 := congrFun h j
      rw [Function.update_self, Function.update_self] at h2
      omega
    rw [Finset.sum_pair hne, u1, u2]
  have h3 : ∀ (j : Fin d) (q : TT d), ‖ch (-Pi.single j 1) q - 1‖ = ‖ch (Pi.single j 1) q - 1‖ := by
    intro j q
    have e : star (ch (Pi.single j 1) q) - 1 = star (ch (Pi.single j 1) q - 1) := by
      rw [star_sub, star_one]
    rw [ch_neg, e, norm_star]
  have h4 : ∫ q, ‖fD S D q‖ ^ 2 * wt q ∂nuT d =
      ∑ j : Fin d, ∫ q, ‖fD S D q‖ ^ 2 * ‖ch (Pi.single j 1) q - 1‖ ^ 2 ∂nuT d := by
    have i6 : ∀ j ∈ (Finset.univ : Finset (Fin d)), Integrable (fun q : TT d =>
        ‖fD S D q‖ ^ 2 * ‖ch (Pi.single j 1) q - 1‖ ^ 2) (nuT d) := fun j _ =>
      int_of_cont
        (((fD_cont S D).norm.pow 2).mul (((ch_cont _).sub continuous_const).norm.pow 2))
    rw [← integral_finsetSum _ i6]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    show ‖fD S D q‖ ^ 2 * wt q = ∑ j : Fin d, ‖fD S D q‖ ^ 2 * ‖ch (Pi.single j 1) q - 1‖ ^ 2
    unfold wt
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [ch_single]
  have h5 : ∑ x ∈ S ∪ S.biUnion latticeNeighbors, ∑ y ∈ latticeNeighbors x, (D x - D y) ^ 2 ≤
      ∑ j : Fin d, (2 * ∫ q, ‖fD S D q‖ ^ 2 * ‖ch (Pi.single j 1) q - 1‖ ^ 2 ∂nuT d) := by
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.sum_add_distrib, two_mul]
    refine add_le_add ?_ (shift_bound S D hS _ _)
    have h6 := shift_bound S D hS (-Pi.single j 1) (S ∪ S.biUnion latticeNeighbors)
    simp only [h3] at h6
    exact h6
  rw [← Finset.mul_sum] at h5
  unfold latticeGradSq
  rw [h4]
  linarith

/-! ### One-dimensional estimates -/

private lemma sin_ge {r A : ℝ} (hr : 0 < r) (h8 : 8 * r ≤ Real.pi) (h1 : r ≤ A)
    (h2 : A ≤ Real.pi - r) : Real.sin r ≤ Real.sin A := by
  rcases le_total A (Real.pi / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h h1
  · rw [← Real.sin_pi_sub A]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

private lemma cos_gap {r A t τ : ℝ} (hr : 0 < r) (h8 : 8 * r ≤ Real.pi) (h1 : r ≤ A)
    (h2 : A ≤ Real.pi - r) (h0 : 0 ≤ τ) (ht : τ * (4 * r / Real.pi) ≤ t) (ht' : t ≤ Real.pi) :
    8 * r * Real.sin r / Real.pi ^ 2 * τ ≤ Real.cos (A - t / 2) - Real.cos (A + t / 2) := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr (by linarith)
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have h3 := sin_ge hr h8 h1 h2
  have h4 : 2 / Real.pi * (t / 2) ≤ Real.sin (t / 2) :=
    Real.mul_le_sin (by linarith) (by linarith)
  rw [← Real.two_mul_sin_mul_sin]
  have h5 : 2 / Real.pi * (τ * (4 * r / Real.pi) / 2) ≤ Real.sin (t / 2) :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) h4
  calc 8 * r * Real.sin r / Real.pi ^ 2 * τ
      = 2 * Real.sin r * (2 / Real.pi * (τ * (4 * r / Real.pi) / 2)) := by
        field_simp; ring
    _ ≤ 2 * Real.sin A * Real.sin (t / 2) :=
        mul_le_mul (by linarith) h5 (by positivity) (by linarith)

private lemma key1 {r κ P τ : ℝ} (hr : 0 < r) (h8 : 8 * r ≤ Real.pi) (h1 : 4 * r ≤ κ)
    (h2 : κ ≤ Real.pi - 4 * r) (hP : |P| ≤ r) (h0 : 0 ≤ τ) (hτ : τ ≤ Real.pi) :
    Real.cos (κ - P + τ * (1 - κ / Real.pi)) ≤
      Real.cos (κ - P) - 8 * r * Real.sin r / Real.pi ^ 2 * τ ∧
    Real.cos (κ - P) + 8 * r * Real.sin r / Real.pi ^ 2 * τ ≤
      Real.cos (κ - P - τ * (κ / Real.pi)) := by
  have hpi := Real.pi_pos
  obtain ⟨hP1, hP2⟩ := abs_le.1 hP
  have a1 : 4 * r / Real.pi ≤ 1 - κ / Real.pi := by
    rw [le_sub_iff_add_le, ← add_div, div_le_one hpi]; linarith
  have a2 : 4 * r / Real.pi ≤ κ / Real.pi := by gcongr
  have a3 : τ * (1 - κ / Real.pi) ≤ Real.pi - κ := by
    have h : Real.pi * (1 - κ / Real.pi) = Real.pi - κ := by field_simp
    rw [← h]
    exact mul_le_mul_of_nonneg_right hτ (le_trans (by positivity) a1)
  have a4 : τ * (κ / Real.pi) ≤ κ := by
    have h : Real.pi * (κ / Real.pi) = κ := by field_simp
    calc τ * (κ / Real.pi) ≤ Real.pi * (κ / Real.pi) :=
          mul_le_mul_of_nonneg_right hτ (le_trans (by positivity) a2)
      _ = κ := h
  have b1 := mul_le_mul_of_nonneg_left a1 h0
  have b2 := mul_le_mul_of_nonneg_left a2 h0
  have b0 : 0 ≤ τ * (4 * r / Real.pi) := by positivity
  constructor
  · have h := cos_gap (A := κ - P + τ * (1 - κ / Real.pi) / 2) hr h8 (by linarith) (by linarith)
      h0 b1 (by linarith)
    rw [add_sub_cancel_right, add_assoc, add_halves] at h
    linarith
  · have h := cos_gap (A := κ - P - τ * (κ / Real.pi) / 2) hr h8 (by linarith) (by linarith)
      h0 b2 (by linarith)
    rw [sub_add_cancel, sub_sub, add_halves] at h
    linarith

/-! ### The slab -/

private def slabV (d : ℕ) (r κ μ s : ℝ) (σ : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {p | (∀ j, |p j| ≤ r / (2 * Real.pi)) ∧
    |dispersion d (fun j => κ - σ j * (2 * Real.pi * p j)) - μ| ≤ s}

private lemma slab_closed (d : ℕ) (r κ μ s : ℝ) (σ : Fin d → ℝ) :
    IsClosed (slabV d r κ μ s σ) := by
  have h1 : IsClosed {p : Fin d → ℝ | ∀ j, |p j| ≤ r / (2 * Real.pi)} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun j => isClosed_le (continuous_apply j).abs continuous_const
  have h2 : Continuous fun p : Fin d → ℝ => fun j => κ - σ j * (2 * Real.pi * p j) :=
    continuous_pi fun j => continuous_const.sub
      (continuous_const.mul (continuous_const.mul (continuous_apply j)))
  exact h1.inter (isClosed_le (((disp_cont d).comp h2).sub continuous_const).abs continuous_const)

private lemma slab_finite (d : ℕ) (r κ μ s : ℝ) (σ : Fin d → ℝ) :
    volume (slabV d r κ μ s σ) ≠ ⊤ := by
  have h : slabV d r κ μ s σ ⊆
      Set.Icc (fun _ => -(r / (2 * Real.pi))) (fun _ => r / (2 * Real.pi)) := fun p hp =>
    ⟨fun j => (abs_le.1 (hp.1 j)).1, fun j => (abs_le.1 (hp.1 j)).2⟩
  exact ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono h)

/-- On each line parallel to the first axis that starts in the small box, the slab contains an
interval of length `s / (4 π d)`. -/
private lemma slab_line {d : ℕ} (hd : 0 < d) {r β κ μ s : ℝ} {σ : Fin d → ℝ} (hr : 0 < r)
    (h8 : 8 * r ≤ Real.pi) (hβ : 0 < β) (hβ1 : β ≤ r / (4 * Real.pi))
    (hβ2 : Real.pi * d * β ≤ Real.sin r * Real.sin (r / 4))
    (h1 : 4 * r ≤ κ) (h2 : κ ≤ Real.pi - 4 * r) (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    (hμ : -2 * ((d : ℝ) * Real.cos κ) = μ) (hs : 0 ≤ s)
    (hs1 : s / (4 * Real.pi * d) ≤ r / (4 * Real.pi)) (p : Fin d → ℝ) (hp : ∀ j, |p j| ≤ β) :
    ∃ a : ℝ, Set.Icc a (a + s / (4 * Real.pi * d)) ⊆
        Set.Icc (-(r / (4 * Real.pi))) (r / (4 * Real.pi)) ∧
      ∀ τ ∈ Set.Icc a (a + s / (4 * Real.pi * d)),
        p + τ • (Pi.single (⟨0, hd⟩ : Fin d) 1 : Fin d → ℝ) ∈ slabV d r κ μ s σ := by
  have hpi := Real.pi_pos
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
  set i0 : Fin d := ⟨0, hd⟩ with hi0
  set e : Fin d → ℝ := Pi.single i0 1 with he
  set l : ℝ := r / (4 * Real.pi) with hl
  have hl0 : 0 < l := by positivity
  have hrl : 2 * Real.pi * l = r / 2 := by rw [hl]; field_simp; ring
  have hrl2 : r / (2 * Real.pi) = 2 * l := by rw [hl]; field_simp; ring
  have he0 : e i0 = 1 := Pi.single_eq_same _ _
  have hej : ∀ j, j ≠ i0 → e j = 0 := fun j hj => Pi.single_eq_of_ne hj _
  have heb : ∀ j, |e j| ≤ 1 := fun j => by
    by_cases h : j = i0
    · rw [h, he0, abs_one]
    · rw [hej j h, abs_zero]; exact zero_le_one
  have hσb : ∀ j, |σ j| = 1 := fun j => by
    rcases hσ j with h | h <;> rw [h] <;> simp
  have hσsq : σ i0 * σ i0 = 1 := by rcases hσ i0 with h | h <;> rw [h] <;> norm_num
  let w : ℝ → ℝ := fun τ => dispersion d (fun j => κ - σ j * (2 * Real.pi * (p j + τ * e j)))
  have hval : ∀ τ : ℝ, dispersion d (fun j => κ - σ j * (2 * Real.pi * (0 + τ * e j))) =
      μ - 2 * (Real.cos (κ - σ i0 * (2 * Real.pi * τ)) - Real.cos κ) := by
    intro τ
    have e1 : ∑ j : Fin d, Real.cos (κ - σ j * (2 * Real.pi * (0 + τ * e j))) =
        Real.cos (κ - σ i0 * (2 * Real.pi * τ)) + ∑ _j ∈ Finset.univ.erase i0, Real.cos κ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      congr 1
      · rw [he0, zero_add, mul_one]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [hej j (Finset.ne_of_mem_erase hj), mul_zero, add_zero, mul_zero, mul_zero, sub_zero]
    have e2 : (d : ℝ) * Real.cos κ =
        Real.cos κ + ∑ _j ∈ Finset.univ.erase i0, Real.cos κ := by
      rw [Finset.add_sum_erase _ (fun _ => Real.cos κ) (Finset.mem_univ i0)]
      simp
    unfold dispersion
    rw [e1, ← hμ, e2]
    ring
  have hlip : ∀ τ : ℝ, |w τ - dispersion d
      (fun j => κ - σ j * (2 * Real.pi * (0 + τ * e j)))| ≤ 2 * d * (2 * Real.pi * β) := by
    intro τ
    refine disp_lip fun j => ?_
    have e1 : κ - σ j * (2 * Real.pi * (p j + τ * e j)) -
        (κ - σ j * (2 * Real.pi * (0 + τ * e j))) = -(σ j * (2 * Real.pi * p j)) := by ring
    rw [e1, abs_neg, abs_mul, hσb, one_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left (hp j) (by positivity)
  have hsm : 2 * (d : ℝ) * (2 * Real.pi * β) ≤ 4 * (Real.sin r * Real.sin (r / 4)) := by linarith
  have hs4 : 0 < Real.sin (r / 4) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hw1 : w (σ i0 * l) ≤ μ := by
    have h := abs_le.1 (hlip (σ i0 * l))
    rw [hval] at h
    have e1 : κ - σ i0 * (2 * Real.pi * (σ i0 * l)) = κ - r / 4 - r / 4 := by
      linear_combination (-(2 * Real.pi * l)) * hσsq - hrl
    have e2 : Real.cos (κ - r / 4 - r / 4) - Real.cos κ =
        2 * Real.sin (κ - r / 4) * Real.sin (r / 4) := by
      rw [Real.two_mul_sin_mul_sin, sub_add_cancel]
    have h3 := mul_le_mul_of_nonneg_right
      (sin_ge (A := κ - r / 4) hr h8 (by linarith) (by linarith)) hs4.le
    rw [e1, e2] at h
    linarith [h.2]
  have hw2 : μ ≤ w (-(σ i0 * l)) := by
    have h := abs_le.1 (hlip (-(σ i0 * l)))
    rw [hval] at h
    have e1 : κ - σ i0 * (2 * Real.pi * -(σ i0 * l)) = κ + r / 4 + r / 4 := by
      linear_combination (2 * Real.pi * l) * hσsq + hrl
    have e2 : Real.cos κ - Real.cos (κ + r / 4 + r / 4) =
        2 * Real.sin (κ + r / 4) * Real.sin (r / 4) := by
      rw [Real.two_mul_sin_mul_sin, add_sub_cancel_right]
    have h3 := mul_le_mul_of_nonneg_right
      (sin_ge (A := κ + r / 4) hr h8 (by linarith) (by linarith)) hs4.le
    rw [e1] at h
    linarith [h.1]
  have hwc : Continuous w := (disp_cont d).comp (continuous_pi fun j => by fun_prop)
  obtain ⟨t0, ht0, hwt⟩ : ∃ t0 : ℝ, |t0| ≤ l ∧ w t0 = μ := by
    obtain ⟨t0, ht0, h⟩ := intermediate_value_uIcc (a := σ i0 * l) (b := -(σ i0 * l))
      hwc.continuousOn (Set.mem_uIcc.2 (Or.inl ⟨hw1, hw2⟩))
    refine ⟨t0, ?_, h⟩
    rcases hσ i0 with h3 | h3
    · rw [h3] at ht0
      rcases Set.mem_uIcc.1 ht0 with h4 | h4 <;> exact abs_le.2 ⟨by linarith [h4.1, h4.2], by linarith [h4.1, h4.2]⟩
    · rw [h3] at ht0
      rcases Set.mem_uIcc.1 ht0 with h4 | h4 <;> exact abs_le.2 ⟨by linarith [h4.1, h4.2], by linarith [h4.1, h4.2]⟩
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht0
  set η : ℝ := s / (4 * Real.pi * d) with hη
  have hη0 : 0 ≤ η := by positivity
  have hηs : 2 * (d : ℝ) * (2 * Real.pi * η) = s := by rw [hη]; field_simp; ring
  have hmem : ∀ τ : ℝ, |τ| ≤ l → |τ - t0| ≤ η → p + τ • e ∈ slabV d r κ μ s σ := by
    intro τ h3 h4
    constructor
    · intro j
      show |p j + τ * e j| ≤ r / (2 * Real.pi)
      have h5 : |τ * e j| ≤ l := by
        rw [abs_mul]
        calc |τ| * |e j| ≤ l * 1 := mul_le_mul h3 (heb j) (abs_nonneg _) hl0.le
          _ = l := mul_one l
      rw [hrl2]
      linarith [abs_add_le (p j) (τ * e j), hp j]
    · show |w τ - μ| ≤ s
      rw [← hwt, ← hηs]
      refine disp_lip fun j => ?_
      have e1 : κ - σ j * (2 * Real.pi * (p j + τ * e j)) -
          (κ - σ j * (2 * Real.pi * (p j + t0 * e j))) =
          -(σ j * (2 * Real.pi * ((τ - t0) * e j))) := by ring
      rw [e1, abs_neg, abs_mul, hσb, one_mul, abs_mul,
        abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc |τ - t0| * |e j| ≤ η * 1 := mul_le_mul h4 (heb j) (abs_nonneg _) hη0
        _ = η := mul_one η
  rcases le_total t0 0 with h | h
  · refine ⟨t0, fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, fun τ hτ => ?_⟩
    exact hmem τ (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
      (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  · refine ⟨t0 - η, fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, fun τ hτ => ?_⟩
    exact hmem τ (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
      (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)

private lemma slab_volume {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) (h8 : 8 * r ≤ Real.pi) :
    ∃ c s1 : ℝ, 0 < c ∧ 0 < s1 ∧ ∀ (κ μ s : ℝ) (σ : Fin d → ℝ), 4 * r ≤ κ →
      κ ≤ Real.pi - 4 * r → (∀ j, σ j = 1 ∨ σ j = -1) → -2 * ((d : ℝ) * Real.cos κ) = μ →
      0 ≤ s → s ≤ s1 → c * s ≤ volume.real (slabV d r κ μ s σ) := by
  have hpi := Real.pi_pos
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hs1 : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr (by linarith)
  have hs4 : 0 < Real.sin (r / 4) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set l : ℝ := r / (4 * Real.pi) with hl
  have hl0 : 0 < l := by positivity
  obtain ⟨β, hβ, hβ1, hβ2⟩ : ∃ β : ℝ, 0 < β ∧ β ≤ l ∧
      Real.pi * d * β ≤ Real.sin r * Real.sin (r / 4) := by
    refine ⟨min l (Real.sin r * Real.sin (r / 4) / (Real.pi * d)),
      lt_min hl0 (by positivity), min_le_left _ _, ?_⟩
    have h := min_le_right l (Real.sin r * Real.sin (r / 4) / (Real.pi * d))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  refine ⟨(2 * β) ^ d / (2 * l * (4 * Real.pi * d)), 4 * Real.pi * d * l, by positivity,
    by positivity, fun κ μ s σ h1 h2 hσ hμ hs hss => ?_⟩
  set η : ℝ := s / (4 * Real.pi * d) with hη
  have hη0 : 0 ≤ η := by positivity
  have hηl : η ≤ l := by rw [hη, div_le_iff₀ (by positivity)]; linarith
  set V := slabV d r κ μ s σ with hV
  have hVm : MeasurableSet V := (slab_closed d r κ μ s σ).measurableSet
  set e : Fin d → ℝ := Pi.single (⟨0, hd⟩ : Fin d) 1 with he
  set P0 : Set (Fin d → ℝ) := Set.Icc (fun _ => -β) (fun _ => β) with hP0
  have hmeas : Measurable (Function.uncurry fun (p : Fin d → ℝ) (τ : ℝ) =>
      V.indicator (1 : (Fin d → ℝ) → ENNReal) (p + τ • e)) := by
    have h3 : Measurable fun q : (Fin d → ℝ) × ℝ => q.1 + q.2 • e :=
      (continuous_fst.add (continuous_snd.smul continuous_const)).measurable
    exact (measurable_one.indicator hVm).comp h3
  have hpt : ∀ p ∈ P0, ENNReal.ofReal η ≤
      ∫⁻ τ in Set.Icc (-l) l, V.indicator (1 : (Fin d → ℝ) → ENNReal) (p + τ • e) := by
    intro p hp
    obtain ⟨a, ha1, ha2⟩ := slab_line hd hr h8 hβ hβ1 hβ2 h1 h2 hσ hμ hs hηl p
      (fun j => abs_le.2 ⟨hp.1 j, hp.2 j⟩)
    calc ENNReal.ofReal η = volume (Set.Icc a (a + η)) := by
          rw [Real.volume_Icc, add_sub_cancel_left]
      _ = ∫⁻ _τ in Set.Icc a (a + η), 1 := (setLIntegral_one _).symm
      _ ≤ ∫⁻ τ in Set.Icc a (a + η), V.indicator (1 : (Fin d → ℝ) → ENNReal) (p + τ • e) :=
          setLIntegral_mono' measurableSet_Icc fun τ hτ => by
            rw [Set.indicator_of_mem (ha2 τ hτ)]; exact le_refl _
      _ ≤ _ := lintegral_mono_set ha1
  have key : ENNReal.ofReal η * volume P0 ≤ volume V * volume (Set.Icc (-l) l) := by
    calc ENNReal.ofReal η * volume P0 = ∫⁻ _p in P0, ENNReal.ofReal η :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ p in P0, ∫⁻ τ in Set.Icc (-l) l,
            V.indicator (1 : (Fin d → ℝ) → ENNReal) (p + τ • e) :=
          setLIntegral_mono' measurableSet_Icc hpt
      _ ≤ ∫⁻ p, ∫⁻ τ in Set.Icc (-l) l,
            V.indicator (1 : (Fin d → ℝ) → ENNReal) (p + τ • e) :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ τ in Set.Icc (-l) l, ∫⁻ p,
            V.indicator (1 : (Fin d → ℝ) → ENNReal) (p + τ • e) :=
          lintegral_lintegral_swap hmeas.aemeasurable
      _ = ∫⁻ _τ in Set.Icc (-l) l, volume V := by
          refine lintegral_congr fun τ => ?_
          rw [lintegral_add_right_eq_self
            (fun p => V.indicator (1 : (Fin d → ℝ) → ENNReal) p) (τ • e)]
          exact lintegral_indicator_one hVm
      _ = volume V * volume (Set.Icc (-l) l) := setLIntegral_const _ _
  have hfin : volume V * volume (Set.Icc (-l) l) ≠ ⊤ :=
    ENNReal.mul_ne_top (slab_finite d r κ μ s σ) isCompact_Icc.measure_ne_top
  have key2 := ENNReal.toReal_mono hfin key
  have v0 : (volume P0).toReal = (2 * β) ^ d := by
    rw [hP0, Real.volume_Icc_pi_toReal (fun _ => by linarith)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    ring
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hη0, v0, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)] at key2
  rw [measureReal_def]
  have e1 : (2 * β) ^ d / (2 * l * (4 * Real.pi * d)) * s = η * (2 * β) ^ d / (2 * l) := by
    rw [hη]; field_simp
  rw [e1, div_le_iff₀ (by positivity)]
  linarith

/-! ### The uniform multiplier bound -/

private lemma compact_kappa {d : ℕ} (hd : 0 < d) {K : Set ℝ} (hK : IsCompact K)
    (hKs : K ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ))) :
    ∃ r : ℝ, 0 < r ∧ 8 * r ≤ Real.pi ∧ ∀ μ ∈ K, ∃ κ : ℝ, 4 * r ≤ κ ∧ κ ≤ Real.pi - 4 * r ∧
      -2 * ((d : ℝ) * Real.cos κ) = μ := by
  have hd' : (0 : ℝ) < 2 * d := by positivity
  have hc : Continuous fun μ : ℝ => Real.arccos (-μ / (2 * d)) :=
    Real.continuous_arccos.comp (continuous_neg.div_const _)
  obtain ⟨a, ha, h⟩ := hK.exists_forall_le'
    (f := fun μ => min (Real.arccos (-μ / (2 * d))) (Real.pi - Real.arccos (-μ / (2 * d))))
    (hc.min (continuous_const.sub hc)).continuousOn (a := 0) (fun μ hμ => by
      have h1 := hKs hμ
      refine lt_min (Real.arccos_pos.2 ?_) (sub_pos.2 (Real.arccos_lt_pi.2 ?_))
      · rw [div_lt_iff₀ hd']; linarith [h1.1]
      · rw [lt_div_iff₀ hd']; linarith [h1.2])
  have hpi := Real.pi_pos
  refine ⟨min (a / 4) (Real.pi / 8), lt_min (by linarith) (by linarith),
    by linarith [min_le_right (a / 4) (Real.pi / 8)], fun μ hμ => ?_⟩
  have h2 := h μ hμ
  have h3 := h2.trans (min_le_left _ _)
  have h4 := h2.trans (min_le_right _ _)
  have h5 := min_le_left (a / 4) (Real.pi / 8)
  have h6 := hKs hμ
  exact ⟨Real.arccos (-μ / (2 * d)), by linarith, by linarith, level_point hd h6.1.le h6.2.le⟩

private lemma cell_integrable {d : ℕ} {f : TT d → ℝ} (hf : Continuous f) (a : Fin d → ℝ) :
    IntegrableOn (fun y : Fin d → ℝ => f (pk y))
      {y : Fin d → ℝ | ∀ i, y i ∈ Set.Ioc (a i) (a i + 1)} := by
  have hpk : Continuous (pk : (Fin d → ℝ) → TT d) :=
    continuous_pi fun j => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply j)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hsub : {y : Fin d → ℝ | ∀ i, y i ∈ Set.Ioc (a i) (a i + 1)} ⊆
      Set.Icc a (fun i => a i + 1) := fun y hy => ⟨fun i => (hy i).1.le, fun i => (hy i).2⟩
  haveI : IsFiniteMeasure
      (volume.restrict {y : Fin d → ℝ | ∀ i, y i ∈ Set.Ioc (a i) (a i + 1)}) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono hsub) isCompact_Icc.measure_lt_top⟩
  exact Integrable.of_bound (hf.comp hpk).aestronglyMeasurable C
    (ae_of_all _ fun y => hC _ (Set.mem_univ _))

set_option maxHeartbeats 1600000 in
private lemma mult_lower {d : ℕ} (hd : 0 < d) {K : Set ℝ} (hK : IsCompact K)
    (hKs : K ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ))) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ ∈ K, ∀ q : TT d, c * wt q ≤ mult d μ q := by
  have hpi := Real.pi_pos
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
  obtain ⟨r, hr, h8, hκ⟩ := compact_kappa hd hK hKs
  obtain ⟨c, s1, hc, hs1, hslab⟩ := slab_volume hd hr h8
  have hsr : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr (by linarith)
  set γ1 : ℝ := 8 * r * Real.sin r / Real.pi ^ 2 with hγ1
  have hγ1p : 0 < γ1 := by positivity
  obtain ⟨γ, hγ, hγa, hγb⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ≤ γ1 ∧ γ * (Real.pi * d) ≤ s1 := by
    refine ⟨min γ1 (s1 / (Real.pi * d)), lt_min hγ1p (by positivity), min_le_left _ _, ?_⟩
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  refine ⟨c * γ ^ 2, by positivity, fun μ hμ q => ?_⟩
  obtain ⟨κ, k1, k2, k3⟩ := hκ μ hμ
  have hy : ∀ j, ∃ y : ℝ, y ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) ∧
      ((y : ℝ) : UnitAddCircle) = q j := fun j => by
    have h : q j ∈ ((↑) : ℝ → UnitAddCircle) '' Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
      rw [AddCircle.coe_image_Ioc_eq (1 : ℝ) (-(1 / 2 : ℝ))]; exact Set.mem_univ _
    exact h
  choose y hy1 hy2 using hy
  have hq : q = pk y := funext fun j => (hy2 j).symm
  set θ : Fin d → ℝ := fun j => |2 * Real.pi * y j| with hθ
  have hθ0 : ∀ j, 0 ≤ θ j := fun j => abs_nonneg _
  have hθ1 : ∀ j, θ j ≤ Real.pi := fun j =>
    abs_le.2 ⟨by nlinarith [(hy1 j).1], by nlinarith [(hy1 j).2]⟩
  set Q : ℝ := ∑ j, θ j with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun j _ => hθ0 j
  have hQ1 : Q ≤ Real.pi * d := by
    have h : Q ≤ ∑ _j : Fin d, Real.pi := Finset.sum_le_sum fun j _ => hθ1 j
    have h' : ∑ _j : Fin d, Real.pi = Real.pi * d := by simp [mul_comm]
    linarith
  -- the weight is at most `Q ^ 2`
  have hwt : wt q ≤ Q ^ 2 := by
    have h1 : ∀ j, ‖(fourier 1 (q j) : ℂ) - 1‖ ≤ θ j := fun j => by
      rw [← hy2 j, fourier_mk, mul_comm _ Complex.I]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
      show |2 * Real.pi * (((1 : ℤ) : ℝ) * y j)| = |2 * Real.pi * y j|
      rw [Int.cast_one, one_mul]
    calc wt q ≤ ∑ j, θ j * Q := Finset.sum_le_sum fun j _ => by
          have h2 : θ j ≤ Q := Finset.single_le_sum (fun i _ => hθ0 i) (Finset.mem_univ j)
          calc ‖(fourier 1 (q j) : ℂ) - 1‖ ^ 2 ≤ θ j ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (h1 j) 2
            _ = θ j * θ j := sq _
            _ ≤ θ j * Q := mul_le_mul_of_nonneg_left h2 (hθ0 j)
      _ = Q ^ 2 := by rw [← Finset.sum_mul, sq]
  set σ : Fin d → ℝ := fun j => if 0 ≤ y j then 1 else -1 with hσdef
  have hσ : ∀ j, σ j = 1 ∨ σ j = -1 := fun j => by
    by_cases h : 0 ≤ y j
    · left; exact if_pos h
    · right; exact if_neg h
  have hσθ : ∀ j, 2 * Real.pi * y j = σ j * θ j := fun j => by
    by_cases h : 0 ≤ y j
    · have e1 : σ j = 1 := if_pos h
      have e2 : θ j = 2 * Real.pi * y j := abs_of_nonneg (by positivity)
      rw [e1, e2, one_mul]
    · have e1 : σ j = -1 := if_neg h
      have e2 : θ j = -(2 * Real.pi * y j) :=
        abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_le.1 h).le)
      rw [e1, e2]; ring
  have hσsq : ∀ j, σ j * σ j = 1 := fun j => by
    rcases hσ j with h | h <;> rw [h] <;> norm_num
  have hcosσ : ∀ j (t : ℝ), Real.cos (-(σ j * t)) = Real.cos t := fun j t => by
    rcases hσ j with h | h <;> rw [h]
    · rw [one_mul, Real.cos_neg]
    · rw [neg_one_mul, neg_neg]
  set b : Fin d → ℝ := fun j => -(σ j * (κ + θ j * (1 - κ / Real.pi))) / (2 * Real.pi) with hb
  have hb2 : ∀ j, 2 * Real.pi * b j = -(σ j * (κ + θ j * (1 - κ / Real.pi))) := fun j =>
    mul_div_cancel₀ _ (by positivity)
  set V := slabV d r κ μ (γ * Q) σ with hV
  have hvol := hslab κ μ (γ * Q) σ k1 k2 hσ k3 (by positivity)
    ((mul_le_mul_of_nonneg_left hQ1 hγ.le).trans hγb)
  -- pointwise bound on the shifted slab
  have hpt : ∀ x : Fin d → ℝ, x + -b ∈ V → γ * Q ≤
      min (max 0 (μ - nE d (q + pk x))) (max 0 (nE d (pk x) - μ)) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    set p : Fin d → ℝ := x + -b with hp
    have hxp : ∀ j, x j = b j + p j := fun j => by
      show x j = b j + (x j + -b j); ring
    have hP : ∀ j, |σ j * (2 * Real.pi * p j)| ≤ r := fun j => by
      have e1 : |σ j| = 1 := by rcases hσ j with h | h <;> rw [h] <;> simp
      rw [abs_mul, e1, one_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have h := hx1 j
      rw [le_div_iff₀ (by positivity)] at h
      linarith
    have hk := fun j => key1 hr h8 k1 k2 (hP j) (hθ0 j) (hθ1 j)
    have c1 : ∀ j, Real.cos (2 * Real.pi * x j) =
        Real.cos (κ - σ j * (2 * Real.pi * p j) + θ j * (1 - κ / Real.pi)) := fun j => by
      rw [← hcosσ j]
      congr 1
      rw [hxp, mul_add, hb2]
      linear_combination (κ + θ j * (1 - κ / Real.pi)) * hσsq j
    have c2 : ∀ j, Real.cos (2 * Real.pi * (y j + x j)) =
        Real.cos (κ - σ j * (2 * Real.pi * p j) - θ j * (κ / Real.pi)) := fun j => by
      rw [← hcosσ j]
      congr 1
      have e1 : 2 * Real.pi * (y j + (b j + p j)) =
          2 * Real.pi * y j + 2 * Real.pi * b j + 2 * Real.pi * p j := by ring
      rw [hxp, e1, hb2, hσθ]
      linear_combination (κ - θ j * (κ / Real.pi)) * hσsq j
    have s1' : nE d (pk x) ≥
        dispersion d (fun j => κ - σ j * (2 * Real.pi * p j)) + 2 * (γ1 * Q) := by
      rw [nE_pk]
      unfold dispersion
      have h : ∑ j, Real.cos (2 * Real.pi * x j) ≤
          ∑ j, (Real.cos (κ - σ j * (2 * Real.pi * p j)) - γ1 * θ j) :=
        Finset.sum_le_sum fun j _ => by rw [c1]; exact (hk j).1
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
      linarith
    have s2' : nE d (q + pk x) ≤
        dispersion d (fun j => κ - σ j * (2 * Real.pi * p j)) - 2 * (γ1 * Q) := by
      have e1 : q + pk x = pk (fun j => y j + x j) := by rw [hq]; rfl
      rw [e1, nE_pk]
      unfold dispersion
      have h : ∑ j, (Real.cos (κ - σ j * (2 * Real.pi * p j)) + γ1 * θ j) ≤
          ∑ j, Real.cos (2 * Real.pi * (y j + x j)) :=
        Finset.sum_le_sum fun j _ => by rw [c2]; exact (hk j).2
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
      linarith
    have h3 := abs_le.1 hx2
    have h4 : γ * Q ≤ γ1 * Q := mul_le_mul_of_nonneg_right hγa hQ0
    exact le_min (le_max_of_le_right (by linarith [h3.2]))
      (le_max_of_le_right (by linarith [h3.1]))
  have hcont : Continuous fun k : TT d =>
      min (max 0 (μ - nE d (q + k))) (max 0 (nE d k - μ)) :=
    (continuous_const.max (continuous_const.sub
      ((nE_cont d).comp (continuous_const.add continuous_id)))).min
      (continuous_const.max ((nE_cont d).sub continuous_const))
  have hcell := cell_integrable hcont (fun j => b j - 1 / 2)
  have hsh : Continuous fun x : Fin d → ℝ => x + -b := continuous_id.add continuous_const
  have hV'm : MeasurableSet ((fun x : Fin d → ℝ => x + -b) ⁻¹' V) :=
    ((slab_closed d r κ μ (γ * Q) σ).preimage hsh).measurableSet
  have hV'v : volume ((fun x : Fin d → ℝ => x + -b) ⁻¹' V) = volume V :=
    measure_preimage_add_right volume (-b) V
  have hsub : (fun x : Fin d → ℝ => x + -b) ⁻¹' V ⊆
      {y : Fin d → ℝ | ∀ i, y i ∈ Set.Ioc (b i - 1 / 2) (b i - 1 / 2 + 1)} := by
    intro x hx i
    have hx' : x + -b ∈ slabV d r κ μ (γ * Q) σ := hx
    have h1 : |x i + -b i| ≤ r / (2 * Real.pi) := hx'.1 i
    have h2 : r / (2 * Real.pi) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    have h3 := abs_le.1 h1
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hm : γ * Q * volume.real V ≤ mult d μ q := by
    have h1 : mult d μ q = ∫ x in {y : Fin d → ℝ | ∀ i, y i ∈ Set.Ioc (b i - 1 / 2) (b i - 1 / 2 + 1)},
        min (max 0 (μ - nE d (q + pk x))) (max 0 (nE d (pk x) - μ)) :=
      cell_int (fun k : TT d => min (max 0 (μ - nE d (q + k))) (max 0 (nE d k - μ)))
        (fun j => b j - 1 / 2)
    have h2 : volume.real V = volume.real ((fun x : Fin d → ℝ => x + -b) ⁻¹' V) := by
      rw [measureReal_def, measureReal_def, hV'v]
    rw [h1, h2]
    refine (setIntegral_ge_of_const_le_real hV'm
      (by rw [hV'v]; exact slab_finite d r κ μ (γ * Q) σ) (fun x hx => hpt x hx)
      (hcell.mono_set hsub)).trans ?_
    exact setIntegral_mono_set hcell
      (ae_of_all _ fun x => show (0 : ℝ) ≤
        min (max 0 (μ - nE d (q + pk x))) (max 0 (nE d (pk x) - μ)) from
        le_min (le_max_left _ _) (le_max_left _ _))
      (Filter.Eventually.of_forall hsub)
  calc c * γ ^ 2 * wt q ≤ c * γ ^ 2 * Q ^ 2 := mul_le_mul_of_nonneg_left hwt (by positivity)
    _ = γ * Q * (c * (γ * Q)) := by ring
    _ ≤ γ * Q * volume.real V := mul_le_mul_of_nonneg_left hvol (by positivity)
    _ ≤ mult d μ q := hm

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
            latticeHopTrace μ S G + freePressureZero d μ * ∑ x ∈ S, D x := by
  have hd0 : 0 < d := by omega
  obtain ⟨c, hc, hm⟩ := mult_lower hd0 hK_comp hK_sub
  refine ⟨c / 2, by positivity, fun μ hμ S D hS hD G hG hH => ?_⟩
  have h1 := energy_lower μ S D hD G hG hH
  have h2 := grad_bound S D hS
  have cF : Continuous fun p : TT d × TT d => ‖fD S D p.1‖ ^ 2 *
      min (max 0 (μ - nE d (p.1 + p.2))) (max 0 (nE d p.2 - μ)) :=
    (((fD_cont S D).comp continuous_fst).norm.pow 2).mul (mult_cont2 d μ)
  have iF : Integrable (fun q => ‖fD S D q‖ ^ 2 * mult d μ q) (nuT d) :=
    ((int_of_cont (ν := (nuT d).prod (nuT d)) cF).integral_prod_left).congr
      (ae_of_all _ fun q => integral_const_mul (‖fD S D q‖ ^ 2) (fun k : TT d =>
        min (max 0 (μ - nE d (q + k))) (max 0 (nE d k - μ))))
  have h3 : c * ∫ q, ‖fD S D q‖ ^ 2 * wt q ∂nuT d ≤
      ∫ q, ‖fD S D q‖ ^ 2 * mult d μ q ∂nuT d := by
    rw [← integral_const_mul]
    refine integral_mono (int_of_cont
      (continuous_const.mul (((fD_cont S D).norm.pow 2).mul (wt_cont d)))) iF fun q => ?_
    show c * (‖fD S D q‖ ^ 2 * wt q) ≤ ‖fD S D q‖ ^ 2 * mult d μ q
    calc c * (‖fD S D q‖ ^ 2 * wt q) = ‖fD S D q‖ ^ 2 * (c * wt q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hm μ hμ q) (sq_nonneg _)
  have h4 := mul_le_mul_of_nonneg_left h2 hc.le
  linarith

/-- Uniform small-band-window measure bound on the torus (used in Lemma 3.3(b)):
    the fraction of torus momenta with `|ε(k) - μ| ≤ λ` is bounded by `ω(λ) + o(1)` with
    `ω(λ) → 0` as `λ → 0⁺`, uniformly in `μ ∈ ℝ`. -/
theorem torus_band_window_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ ω : ℝ → ℝ, Filter.Tendsto ω (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      ∀ (μ lam : ℝ), 0 < lam →
        ∀ ε : ℝ, 0 < ε →
          ∀ᶠ (L : ℕ) in Filter.atTop,
            ∀ (hL : 3 ≤ L),
              letI : NeZero L := neZeroOfThreeLe hL
              (((Finset.univ.filter fun k : Torus d L =>
                  |dispersion d (torusMom L k) - μ| ≤ lam).card : ℝ) /
                ((L ^ d : ℕ) : ℝ)) ≤ ω lam + ε := by
  have hd0 : 0 < d := by omega
  have hbd : ∀ lam : ℝ, BddAbove (Set.range fun μ : ℝ =>
      Nf d (μ + 2 * lam) - Nf d (μ - 2 * lam)) := fun lam => by
    refine ⟨1, ?_⟩
    rintro _ ⟨μ, rfl⟩
    show Nf d (μ + 2 * lam) - Nf d (μ - 2 * lam) ≤ 1
    linarith [Nf_le_one d (μ + 2 * lam), Nf_nonneg d (μ - 2 * lam)]
  refine ⟨fun lam => ⨆ μ : ℝ, (Nf d (μ + 2 * lam) - Nf d (μ - 2 * lam)), ?_, ?_⟩
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := Nf_unif hd0 (half_pos hε)
    refine ⟨δ / 4, by positivity, fun lam hlam hd1 => ?_⟩
    have hlam' : 0 < lam := hlam
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam'] at hd1
    rw [Real.dist_eq, sub_zero]
    have h1 : (⨆ μ : ℝ, (Nf d (μ + 2 * lam) - Nf d (μ - 2 * lam))) ≤ ε / 2 :=
      ciSup_le fun μ => (le_abs_self _).trans (h _ _ (by
        have h2 : μ + 2 * lam - (μ - 2 * lam) = 4 * lam := by ring
        rw [h2, abs_of_pos (by positivity)]
        linarith)).le
    have h3 : 0 ≤ ⨆ μ : ℝ, (Nf d (μ + 2 * lam) - Nf d (μ - 2 * lam)) :=
      le_ciSup_of_le (hbd lam) 0 (sub_nonneg.2 (Nf_mono d (by linarith)))
    rw [abs_of_nonneg h3]
    linarith
  · intro μ lam hlam ε hε
    filter_upwards [mesh_small d hlam] with L hL hL3
    haveI : NeZero L := neZeroOfThreeLe hL3
    have h1 := grid_window d L (μ := μ) hlam hL
    have h2 := le_ciSup (hbd lam) μ
    have h3 := h1.trans h2
    exact h3.trans (le_add_of_nonneg_right hε.le)

/-- Convergence of the discrete torus free-electron density and ground-state pressure Riemann
    sums to `freeDensity d μ` and `freePressureZero d μ`, uniformly on compact `K ⊆ (-2d, 2d)`. -/
theorem torus_free_band_riemann_convergence (d : ℕ) (hd : 2 ≤ d) (K : Set ℝ)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ))) :
    (∀ ε : ℝ, 0 < ε →
      ∀ᶠ (L : ℕ) in Filter.atTop, ∀ (hL : 3 ≤ L),
        letI : NeZero L := neZeroOfThreeLe hL
        ∀ μ ∈ K,
          |(((Finset.univ.filter fun k : Torus d L =>
              dispersion d (torusMom L k) < μ).card : ℝ) / ((L ^ d : ℕ) : ℝ)) -
            freeDensity d μ| ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε →
      ∀ᶠ (L : ℕ) in Filter.atTop, ∀ (hL : 3 ≤ L),
        letI : NeZero L := neZeroOfThreeLe hL
        ∀ μ ∈ K,
          |((∑ k : Torus d L, max 0 (μ - dispersion d (torusMom L k))) /
              ((L ^ d : ℕ) : ℝ)) -
            freePressureZero d μ| ≤ ε) := by
  have hd0 : 0 < d := by omega
  constructor
  · intro ε hε
    obtain ⟨δ, hδ, h⟩ := Nf_unif hd0 hε
    filter_upwards [mesh_small d (half_pos hδ)] with L hL hL3
    haveI : NeZero L := neZeroOfThreeLe hL3
    intro μ _
    have h1 := grid_density d L (μ := μ) hL
    have h2 := abs_lt.1 (h (μ - δ / 2) μ (by
      rw [show μ - δ / 2 - μ = -(δ / 2) by ring, abs_neg, abs_of_pos (half_pos hδ)]
      linarith))
    have h3 := abs_lt.1 (h (μ + δ / 2) μ (by
      rw [show μ + δ / 2 - μ = δ / 2 by ring, abs_of_pos (half_pos hδ)]
      linarith))
    rw [freeDensity_eq]
    exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h3.2]⟩
  · intro ε hε
    filter_upwards [mesh_small d hε] with L hL hL3
    haveI : NeZero L := neZeroOfThreeLe hL3
    intro μ _
    exact grid_pressure d L hL

/-- Basic continuity and strict monotonicity of `freeDensity d` and `freePressureZero d` on
    `(-2d, 2d)`, with `(p_0)'(μ) = n(μ)` and `n((-2d, 2d)) = (0, 1)`. -/
theorem free_band_properties (d : ℕ) (hd : 2 ≤ d) :
    Continuous (freeDensity d) ∧
    StrictMonoOn (freeDensity d) (Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ))) ∧
    (∀ μ ∈ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ)), freeDensity d μ ∈ Set.Ioo (0 : ℝ) 1) ∧
    (∀ n ∈ Set.Ioo (0 : ℝ) 1,
      ∃! μ : ℝ, μ ∈ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ)) ∧ freeDensity d μ = n) ∧
    (∀ μ : ℝ, HasDerivAt (freePressureZero d) (freeDensity d μ) μ) ∧
    ConvexOn ℝ Set.univ (freePressureZero d) := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd0
  have hf : freeDensity d = Nf d := funext (freeDensity_eq d)
  rw [hf]
  have hs : StrictMonoOn (Nf d) (Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ))) :=
    fun a ha b hb hab => Nf_strict hd0 ha.1.le hab hb.2.le
  refine ⟨Nf_cont hd0, hs, ?_, ?_, pressure_deriv hd0, ?_⟩
  · intro μ hμ
    constructor
    · have h := Nf_strict hd0 le_rfl hμ.1 hμ.2.le
      rwa [Nf_zero d le_rfl] at h
    · have h := Nf_strict hd0 hμ.1.le hμ.2 le_rfl
      rwa [Nf_one hd0 le_rfl] at h
  · intro n hn
    have h := intermediate_value_Icc (show -(2 * (d : ℝ)) ≤ 2 * (d : ℝ) by linarith)
      (Nf_cont hd0).continuousOn
    rw [Nf_zero d le_rfl, Nf_one hd0 le_rfl] at h
    obtain ⟨μ, hμ, hn'⟩ := h ⟨hn.1.le, hn.2.le⟩
    have h1 : -(2 * (d : ℝ)) < μ := by
      refine lt_of_le_of_ne hμ.1 fun h1 => ?_
      rw [← h1, Nf_zero d le_rfl] at hn'
      exact absurd hn' (ne_of_lt hn.1)
    have h2 : μ < 2 * (d : ℝ) := by
      refine lt_of_le_of_ne hμ.2 fun h2 => ?_
      rw [h2, Nf_one hd0 le_rfl] at hn'
      exact absurd hn'.symm (ne_of_lt hn.2)
    exact ⟨μ, ⟨⟨h1, h2⟩, hn'⟩, fun y hy => hs.injOn hy.1 ⟨h1, h2⟩ (hy.2.trans hn'.symm)⟩
  · refine Monotone.convexOn_univ_of_deriv
      (fun μ => (pressure_deriv hd0 μ).differentiableAt) ?_
    have h : deriv (freePressureZero d) = Nf d := funext fun μ => (pressure_deriv hd0 μ).deriv
    rw [h]
    exact Nf_mono d

end FalicovKimball
