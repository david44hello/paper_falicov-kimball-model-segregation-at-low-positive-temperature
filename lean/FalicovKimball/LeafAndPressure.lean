/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import FalicovKimball.TorusGas
public import FalicovKimball.Gluing
public import FalicovKimball.Contours

/-!
# Track D: Leaf Free Energy (Proposition 6.1), Diagonal Pressure Limit (Proposition 3.2),
and Density Bounds (Lemma 3.3)
-/

@[expose] public section

namespace FalicovKimball

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! ### Auxiliary lemmas for Propositions 6.1 and 3.2 -/

private theorem repulsion_ge_mono {U : Repulsion} {x y : ℝ} (hxy : x ≤ y) (hU : U.ge y) :
    U.ge x := by
  cases U with
  | finite u => exact le_trans hxy hU
  | infinite => trivial

private theorem levelSide_pos' {s : ℕ} (hs : 0 < s) : ∀ j : ℕ, 0 < levelSide s j
  | 0 => hs
  | 1 => hs
  | j + 2 => by
      have h := levelSide_pos' hs (j + 1)
      have h2 : levelSide s (j + 2) = (levelSide s (j + 1)) ^ 2 := rfl
      rw [h2]
      exact Nat.pow_pos h

private theorem levelSide_mono' {s : ℕ} (hs : 0 < s) : Monotone (levelSide s) := by
  refine monotone_nat_of_le_succ ?_
  intro j
  cases j with
  | zero => exact le_refl _
  | succ j =>
      have h2 : levelSide s (j + 1 + 1) = (levelSide s (j + 1)) ^ 2 := rfl
      rw [h2, pow_two]
      exact Nat.le_mul_of_pos_left _ (levelSide_pos' hs (j + 1))

/-- The free energy as one sum over heavy configurations. -/
private theorem freeEnergyFunc_eq_sum {d L : ℕ} [NeZero L] {U : Repulsion} (T μ μh : ℝ)
    (f : State d L U) :
    freeEnergyFunc d L U T μ μh f =
      ∑ W : Finset (Torus d L), f.heavyLaw W *
        ((elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) - μh * (W.card : ℝ)) +
          T * Real.log (f.heavyLaw W)) := by
  unfold freeEnergyFunc shannonEnt
  rw [mul_neg, sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun W _ => ?_
  ring

/-- Conditioning a state on a set `S` of heavy configurations of positive probability. -/
private theorem exists_conditioned_state {d L : ℕ} [NeZero L] {U : Repulsion} (T μ μh : ℝ)
    (f : State d L U) (S : Finset (Finset (Torus d L))) (p : ℝ)
    (hp : ∑ W ∈ S, f.heavyLaw W = p) (hp0 : 0 < p) :
    ∃ g : State d L U, (∀ W, 0 < g.heavyLaw W → W ∈ S) ∧
      p * freeEnergyFunc d L U T μ μh g + T * (p * Real.log p) =
        ∑ W ∈ S, f.heavyLaw W *
          ((elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) - μh * (W.card : ℝ)) +
            T * Real.log (f.heavyLaw W)) := by
  classical
  let g : State d L U :=
    { heavyLaw := fun W => if W ∈ S then f.heavyLaw W / p else 0
      heavyLaw_nonneg := by
        intro W
        show 0 ≤ (if W ∈ S then f.heavyLaw W / p else 0)
        split_ifs
        · exact div_nonneg (f.heavyLaw_nonneg W) hp0.le
        · exact le_refl _
      heavyLaw_sum := by
        show ∑ W : Finset (Torus d L), (if W ∈ S then f.heavyLaw W / p else 0) = 1
        rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, hp, div_self hp0.ne']
      dm := f.dm
      dm_admissible := f.dm_admissible }
  have hgin : ∀ W ∈ S, g.heavyLaw W = f.heavyLaw W / p := fun W hW => if_pos hW
  have hgout : ∀ W, W ∉ S → g.heavyLaw W = 0 := fun W hW => if_neg hW
  refine ⟨g, ?_, ?_⟩
  · intro W hW
    by_contra hWS
    rw [hgout W hWS] at hW
    exact lt_irrefl _ hW
  · have h1 : freeEnergyFunc d L U T μ μh g =
        ∑ W ∈ S, (f.heavyLaw W / p) *
          ((elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) - μh * (W.card : ℝ)) +
            T * Real.log (f.heavyLaw W / p)) := by
      rw [freeEnergyFunc_eq_sum]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun W hW => ?_
        show (f.heavyLaw W / p) *
            ((elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) - μh * (W.card : ℝ)) +
              T * Real.log (f.heavyLaw W / p)) =
          g.heavyLaw W *
            ((elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) - μh * (W.card : ℝ)) +
              T * Real.log (g.heavyLaw W))
        rw [hgin W hW]
      · intro W _ hW
        rw [hgout W hW, zero_mul]
    have h2 : T * (p * Real.log p) = ∑ W ∈ S, f.heavyLaw W * (T * Real.log p) := by
      rw [← Finset.sum_mul, hp]
      ring
    rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun W _ => ?_
    by_cases h0 : f.heavyLaw W = 0
    · rw [h0]
      simp
    · rw [Real.log_div h0 hp0.ne']
      have h3 : p * (f.heavyLaw W / p) = f.heavyLaw W := mul_div_cancel₀ _ hp0.ne'
      have h4 : ∀ X Y : ℝ, p * (f.heavyLaw W / p * X) + f.heavyLaw W * Y =
          f.heavyLaw W * (X + Y) := by
        intro X Y
        calc p * (f.heavyLaw W / p * X) + f.heavyLaw W * Y =
              (p * (f.heavyLaw W / p)) * X + f.heavyLaw W * Y := by ring
          _ = f.heavyLaw W * (X + Y) := by rw [h3]; ring
      rw [h4]
      ring

/-- Gibbs decomposition of a state along the fibres of a map `leaf`. -/
private theorem freeEnergy_ge_of_fibers {d L : ℕ} [NeZero L] {U : Repulsion} {ι : Type*}
    [DecidableEq ι] (T : ℝ) (hT : 0 < T) (μ μh : ℝ) (f : State d L U)
    (leaf : Finset (Torus d L) → ι) (pay : ι → ℝ) (a Kp : ℝ)
    (h : ∀ (lam : ι) (g : State d L U), (∀ W, 0 < g.heavyLaw W → leaf W = lam) →
      a + Kp * pay lam ≤ freeEnergyFunc d L U T μ μh g) :
    a - T * Real.log (∑ lam ∈ (Finset.univ : Finset (Finset (Torus d L))).image leaf,
        Real.exp (-(Kp / T) * pay lam)) ≤
      freeEnergyFunc d L U T μ μh f := by
  classical
  let S : ι → Finset (Finset (Torus d L)) := fun lam =>
    (Finset.univ : Finset (Finset (Torus d L))).filter fun W => leaf W = lam
  let p : ι → ℝ := fun lam => ∑ W ∈ S lam, f.heavyLaw W
  let I : Finset ι := (Finset.univ : Finset (Finset (Torus d L))).image leaf
  have hmaps : ∀ W ∈ (Finset.univ : Finset (Finset (Torus d L))), leaf W ∈ I :=
    fun W hW => Finset.mem_image_of_mem _ hW
  have hp0 : ∀ lam ∈ I, 0 ≤ p lam := fun lam _ =>
    Finset.sum_nonneg fun W _ => f.heavyLaw_nonneg W
  have hp1 : ∑ lam ∈ I, p lam = 1 := by
    have h1 := Finset.sum_fiberwise_of_maps_to hmaps f.heavyLaw
    exact h1.trans f.heavyLaw_sum
  have hI : I.Nonempty := ⟨leaf ∅, hmaps ∅ (Finset.mem_univ _)⟩
  have hgibbs : -T * Real.log (∑ lam ∈ I, Real.exp (-(Kp * pay lam) / T)) ≤
      ∑ lam ∈ I, p lam * (Kp * pay lam + T * Real.log (p lam)) :=
    gibbs_variational_finset I hI p (fun lam => Kp * pay lam) hp0 hp1 T hT
  have hexp : ∑ lam ∈ I, Real.exp (-(Kp * pay lam) / T) =
      ∑ lam ∈ I, Real.exp (-(Kp / T) * pay lam) := by
    refine Finset.sum_congr rfl fun lam _ => ?_
    congr 1
    ring
  have hfib : ∀ lam ∈ I, p lam * a + p lam * (Kp * pay lam + T * Real.log (p lam)) ≤
      ∑ W ∈ S lam, f.heavyLaw W *
        ((elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) - μh * (W.card : ℝ)) +
          T * Real.log (f.heavyLaw W)) := by
    intro lam hlam
    rcases (hp0 lam hlam).eq_or_lt with h0 | hpos
    · have hz : ∀ W ∈ S lam, f.heavyLaw W = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun W _ => f.heavyLaw_nonneg W).mp h0.symm
      have hr : ∑ W ∈ S lam, f.heavyLaw W *
          ((elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) - μh * (W.card : ℝ)) +
            T * Real.log (f.heavyLaw W)) = 0 :=
        Finset.sum_eq_zero fun W hW => by rw [hz W hW, zero_mul]
      rw [hr, ← h0]
      simp
    · obtain ⟨g, hg, hgE⟩ := exists_conditioned_state T μ μh f (S lam) (p lam) rfl hpos
      have h1 := h lam g fun W hW => (Finset.mem_filter.mp (hg W hW)).2
      have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
      rw [← hgE]
      have h3 : p lam * a + p lam * (Kp * pay lam + T * Real.log (p lam)) =
          p lam * (a + Kp * pay lam) + T * (p lam * Real.log (p lam)) := by ring
      rw [h3]
      exact add_le_add h2 (le_refl _)
  have hsum := Finset.sum_le_sum hfib
  have hF : freeEnergyFunc d L U T μ μh f =
      ∑ lam ∈ I, ∑ W ∈ S lam, f.heavyLaw W *
        ((elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) - μh * (W.card : ℝ)) +
          T * Real.log (f.heavyLaw W)) := by
    rw [freeEnergyFunc_eq_sum]
    exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  rw [← hF, Finset.sum_add_distrib, ← Finset.sum_mul, hp1, one_mul] at hsum
  rw [hexp] at hgibbs
  have hgoal : a - T * Real.log (∑ lam ∈ I, Real.exp (-(Kp / T) * pay lam)) ≤
      freeEnergyFunc d L U T μ μh f := by linarith
  exact hgoal

/-- Leaf bounds and the count of leaves give a bound for the pressure. -/
private theorem pressure_of_leaf_bounds {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk0 : 0 < k) (hL : 3 ≤ L) (U : Repulsion) (T : ℝ) (hT : 0 < T) (μ μL b : ℝ) (M : ℕ)
    (a Kp B : ℝ)
    (h61 : ∀ (lam : Leaf d s k L) (f : State d L U),
      (∀ W : Finset (Torus d L), 0 < f.heavyLaw W → leafOf hk0 M b W = lam) →
      a + Kp * (payCount hk0 lam : ℝ) ≤ freeEnergyFunc d L U T μ μL f)
    (h71 : letI := Classical.decEq (Leaf d s k L)
      Real.log (∑ lam ∈ (Finset.univ : Finset (Finset (Torus d L))).image
          (leafOf (s := s) hk0 M b), Real.exp (-(Kp / T) * (payCount hk0 lam : ℝ))) ≤ B) :
    a - T * B ≤ -finitePressure d L U T μ μL * ((L ^ d : ℕ) : ℝ) := by
  obtain ⟨f, hf, -⟩ := exists_finitePressure_minimizer (d := d) hL U T hT μ μL
  have h1 := @freeEnergy_ge_of_fibers d L _ U (Leaf d s k L) (Classical.decEq (Leaf d s k L))
    T hT μ μL f (leafOf (s := s) hk0 M b) (fun lam => (payCount hk0 lam : ℝ)) a Kp h61
  have h2 : a - T * B ≤ freeEnergyFunc d L U T μ μL f :=
    (sub_le_sub_left (mul_le_mul_of_nonneg_left h71 hT.le) a).trans h1
  rw [hf] at h2
  exact h2

/-- A function on the torus grid that agrees on neighbours is constant. -/
private theorem const_of_gridNeighbor {d m : ℕ} [NeZero m] {α : Type*} (g : Torus d m → α)
    (hg : ∀ c c' : Torus d m, gridNeighbor c c' → g c' = g c) (c : Torus d m) :
    g c = g 0 := by
  have key : ∀ (n : ℕ) (v : Fin d → ℕ), (∀ j, v j ≤ n) →
      g (fun j => ((v j : ℕ) : ZMod m)) = g 0 := by
    intro n
    induction n with
    | zero =>
        intro v hv
        have h0 : (fun j => ((v j : ℕ) : ZMod m)) = (0 : Torus d m) := by
          funext j
          have hj : v j = 0 := Nat.le_zero.mp (hv j)
          simp [hj]
        rw [h0]
    | succ n ih =>
        intro v hv
        have h1 := ih (fun j => v j - 1) (fun j => by
          have hj := hv j
          show v j - 1 ≤ n
          omega)
        by_cases heq : (fun j => ((v j - 1 : ℕ) : ZMod m)) = (fun j => ((v j : ℕ) : ZMod m))
        · rw [← heq]
          exact h1
        · refine (hg (fun j => ((v j - 1 : ℕ) : ZMod m))
            (fun j => ((v j : ℕ) : ZMod m)) ⟨heq, fun j => ?_⟩).trans h1
          rcases Nat.eq_zero_or_pos (v j) with h0 | hpos
          · left
            simp [h0]
          · right
            left
            have h2 : v j = (v j - 1) + 1 := by omega
            calc ((v j : ℕ) : ZMod m) = (((v j - 1) + 1 : ℕ) : ZMod m) :=
                  congrArg (Nat.cast : ℕ → ZMod m) h2
              _ = ((v j - 1 : ℕ) : ZMod m) + 1 := Nat.cast_succ _
  have h := key m (fun j => (c j).val) (fun j => (ZMod.val_lt (c j)).le)
  have hc : (fun j => (((c j).val : ℕ) : ZMod m)) = c := by
    funext j
    exact ZMod.natCast_zmod_val (c j)
  rw [← hc]
  exact h

/-- The cubes of side `t` cut every set of sites into disjoint pieces. -/
private theorem sum_card_inter_cubeSites {d L t : ℕ} [NeZero L] [NeZero (L / t)]
    (ht : t ∣ L) (S : Finset (Torus d L)) :
    ∑ c : Torus d (L / t), (S ∩ cubeSites L t c).card = S.card := by
  have hlt : ∀ a : ZMod L, a.val / t < L / t := by
    intro a
    refine Nat.div_lt_of_lt_mul ?_
    rw [Nat.mul_div_cancel' ht]
    exact ZMod.val_lt a
  have h1 := Finset.card_eq_sum_card_fiberwise (s := S)
    (t := (Finset.univ : Finset (Torus d (L / t))))
    (f := fun (x : Torus d L) (j : Fin d) => (((x j).val / t : ℕ) : ZMod (L / t)))
    (fun x _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [h1]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  ext x
  simp only [cubeSites, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    funext j
    show (((x j).val / t : ℕ) : ZMod (L / t)) = c j
    rw [h j]
    exact ZMod.natCast_zmod_val (c j)
  · intro h j
    have hj : (((x j).val / t : ℕ) : ZMod (L / t)) = c j := congrFun h j
    rw [← hj, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt (x j))]

private theorem card_torus {d L : ℕ} [NeZero L] :
    (Finset.univ : Finset (Torus d L)).card = L ^ d := by
  first
    | rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    | simp [ZMod.card]

/-- If a set has density at most `θ` in every cube, it has density at most `θ`. -/
private theorem card_le_of_cube_density {d L t : ℕ} [NeZero L] [NeZero (L / t)]
    (ht : t ∣ L) (S : Finset (Torus d L)) (θ : ℝ)
    (h : ∀ c : Torus d (L / t),
      ((S ∩ cubeSites L t c).card : ℝ) ≤ θ * ((cubeSites (d := d) L t c).card : ℝ)) :
    (S.card : ℝ) ≤ θ * ((L ^ d : ℕ) : ℝ) := by
  have h1 := Finset.sum_le_sum fun c (_ : c ∈ (Finset.univ : Finset (Torus d (L / t)))) => h c
  have h2 : ∑ c : Torus d (L / t), ((cubeSites (d := d) L t c).card : ℝ) =
      ((L ^ d : ℕ) : ℝ) := by
    have h3 := sum_card_inter_cubeSites (d := d) ht (Finset.univ : Finset (Torus d L))
    simp only [Finset.univ_inter] at h3
    rw [card_torus] at h3
    rw [← h3, Nat.cast_sum]
  rw [← Finset.mul_sum, h2, ← Nat.cast_sum, sum_card_inter_cubeSites ht S] at h1
  exact h1

private theorem payCountIn_le_payCount {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) (lam : Leaf d s k L) (A : Finset (Torus d L)) :
    payCountIn hk lam A ≤ payCount hk lam := by
  dsimp only [payCountIn, payCount]
  exact Nat.add_le_add
    (Finset.card_le_card fun q hq => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2.2⟩)
    (Finset.card_le_card fun p hp => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.2.2⟩)

/-- Without contour the configuration is electron-rich or heavy-rich on the whole torus,
    and the alternative is the same for all configurations of the leaf. -/
private theorem dichotomy_of_payCount_zero (d : ℕ) (hd : 2 ≤ d) {s k L M : ℕ} (hk : 2 ≤ k)
    [NeZero L] [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hM : 20 ≤ M) (hMs : M + 2 ≤ s) (hdiv : levelSide s k ∣ L) (hL : 3 * levelSide s k ≤ L)
    (b : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1 / 16) (hk0 : 0 < k) (lam : Leaf d s k L)
    (hpay : payCount hk0 lam = 0) :
    (∀ W : Finset (Torus d L), leafOf hk0 M b W = lam →
      (W.card : ℝ) ≤ 2 * b * ((L ^ d : ℕ) : ℝ)) ∨
    (∀ W : Finset (Torus d L), leafOf hk0 M b W = lam →
      (((Finset.univ \ W : Finset (Torus d L)).card : ℕ) : ℝ) ≤ 2 * b * ((L ^ d : ℕ) : ℝ)) := by
  let top : Fin k := ⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩
  haveI hne : NeZero (L / levelSide s (k - 1 + 1)) := hgrid top
  have hkk : k - 1 + 1 = k := by omega
  have hdiv' : levelSide s (k - 1 + 1) ∣ L := by rw [hkk]; exact hdiv
  let lab : Torus d (L / levelSide s (k - 1 + 1)) → BlockLabel := fun c =>
    (lam.label (⟨top, c⟩ : GridBlock d s k L)).getD .n
  -- every configuration of the leaf has the density that the common label prescribes
  have main : ∀ W : Finset (Torus d L), leafOf hk0 M b W = lam →
      (lab 0 = .e ∧ (W.card : ℝ) ≤ 2 * b * ((L ^ d : ℕ) : ℝ)) ∨
      (lab 0 = .h ∧ (((Finset.univ \ W : Finset (Torus d L)).card : ℕ) : ℝ) ≤
        2 * b * ((L ^ d : ℕ) : ℝ)) := by
    intro W hW
    obtain ⟨c₁, C₁, _, _, h51⟩ := lemma_5_1 d hd
    have hc := (h51 b hb0 hb1 M s k L hk hM hMs hdiv hL W).2.2.1
    have hinv := @leaf_termination_invariants d s k L hd hk _ hgrid M hM hMs hdiv hL b hb0 hb1 W
    have hinv2 := hinv.2.1
    have hinv3 := hinv.2.2
    rw [hW] at hc hinv2 hinv3
    have hdeep : ∀ c : Torus d (L / levelSide s (k - 1 + 1)),
        isDeepBlock lam.read (fun B' => (lam.label B').getD .n)
          (⟨top, c⟩ : GridBlock d s k L) := by
      intro c
      by_contra hnd
      have h1 := hc (⟨top, c⟩ : GridBlock d s k L) (show 0 < k - 1 by omega)
        ((hinv3 c).2 hnd)
      have h2 := payCountIn_le_payCount hk0 lam
        (blockNeighborhood (⟨top, c⟩ : GridBlock d s k L))
      have h3 : 1 ≤ payCount hk0 lam := le_trans h1 h2
      rw [hpay] at h3
      omega
    have hconst : ∀ c, lab c = lab 0 := by
      intro c
      refine const_of_gridNeighbor lab (fun c c' hcc => ?_) c
      exact (hdeep c).2.2.2.2 c' hcc (hinv3 c').1
    have hcase := hinv2 _ (hdeep 0)
    rcases hcase with ⟨h0, -⟩ | ⟨h0, -⟩
    · left
      have hl0 : lab 0 = .e :=
          congrArg (fun o : Option BlockLabel => o.getD .n) h0
      refine ⟨hl0, card_le_of_cube_density hdiv' W (2 * b) fun c => ?_⟩
      rcases hinv2 _ (hdeep c) with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exfalso
        have hl : lab c = .h :=
          congrArg (fun o : Option BlockLabel => o.getD .n) h1
        rw [hconst c, hl0] at hl
        cases hl
    · right
      have hl0 : lab 0 = .h :=
          congrArg (fun o : Option BlockLabel => o.getD .n) h0
      refine ⟨hl0, card_le_of_cube_density hdiv' _ (2 * b) fun c => ?_⟩
      rcases hinv2 _ (hdeep c) with ⟨h1, _⟩ | ⟨_, h2⟩
      · exfalso
        have hl : lab c = .e :=
          congrArg (fun o : Option BlockLabel => o.getD .n) h1
        rw [hconst c, hl0] at hl
        cases hl
      · have hset : (Finset.univ \ W) ∩ cubeSites L (levelSide s (k - 1 + 1)) c =
            cubeSites L (levelSide s (k - 1 + 1)) c \ W := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact and_comm
        rw [hset]
        exact h2
  by_cases hl : lab 0 = .e
  · left
    intro W hW
    rcases main W hW with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · rw [hl] at h1
      cases h1
  · right
    intro W hW
    rcases main W hW with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd h1 hl
    · exact h2
private theorem volume_pos {d L : ℕ} [NeZero L] : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := by
  have h : 0 < L ^ d := Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne L))
  exact_mod_cast h

private theorem phiE_mul_le_restrictedFe {d L : ℕ} [NeZero L] (hL : 3 ≤ L) (U : Repulsion)
    (T : ℝ) (hT : 0 < T) (μ μL b : ℝ) (s : ℕ) (f : State d L U) :
    phiE d L U T μ μL b s * ((L ^ d : ℕ) : ℝ) ≤ restrictedFe d L U T μ μL b s f := by
  have hN : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := volume_pos
  rw [← le_div_iff₀ hN]
  unfold phiE
  refine csInf_le ⟨-finitePressure d L U T μ μL, ?_⟩ ⟨f, rfl⟩
  rintro v ⟨g, rfl⟩
  rw [le_div_iff₀ hN]
  refine (freeEnergyFunc_ge_neg_finitePressure hL U T hT μ μL g).trans ?_
  unfold restrictedFe
  exact le_add_of_nonneg_right
    (mul_nonneg (div_nonneg hN.le (Nat.cast_nonneg _)) (le_max_left _ _))

private theorem phiH_mul_le_restrictedFh {d L : ℕ} [NeZero L] (hL : 3 ≤ L) (U : Repulsion)
    (T : ℝ) (hT : 0 < T) (μ μL b : ℝ) (s : ℕ) (f : State d L U) :
    phiH d L U T μ μL b s * ((L ^ d : ℕ) : ℝ) ≤ restrictedFh d L U T μ μL b s f := by
  have hN : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := volume_pos
  rw [← le_div_iff₀ hN]
  unfold phiH
  refine csInf_le ⟨-finitePressure d L U T μ μL, ?_⟩ ⟨f, rfl⟩
  rintro v ⟨g, rfl⟩
  rw [le_div_iff₀ hN]
  refine (freeEnergyFunc_ge_neg_finitePressure hL U T hT μ μL g).trans ?_
  unfold restrictedFh
  exact le_add_of_nonneg_right
    (mul_nonneg (div_nonneg hN.le (Nat.cast_nonneg _)) (le_max_left _ _))

/-- An upper bound for `|W|` on the support of the law bounds the heavy density. -/
private theorem heavyDensity_le_of_support {d L : ℕ} [NeZero L] {U : Repulsion}
    (f : State d L U) (θ : ℝ)
    (h : ∀ W, 0 < f.heavyLaw W → (W.card : ℝ) ≤ θ * ((L ^ d : ℕ) : ℝ)) :
    heavyDensityFinite f ≤ θ := by
  unfold heavyDensityFinite
  rw [div_le_iff₀ (volume_pos (d := d) (L := L))]
  have h1 : ∑ W : Finset (Torus d L), f.heavyLaw W * (W.card : ℝ) ≤
      ∑ W : Finset (Torus d L), f.heavyLaw W * (θ * ((L ^ d : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun W _ => ?_
    rcases (f.heavyLaw_nonneg W).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · exact mul_le_mul_of_nonneg_left (h W hpos) hpos.le
  rwa [← Finset.sum_mul, f.heavyLaw_sum, one_mul] at h1

private theorem le_heavyDensity_of_support {d L : ℕ} [NeZero L] {U : Repulsion}
    (f : State d L U) (θ : ℝ)
    (h : ∀ W, 0 < f.heavyLaw W → θ * ((L ^ d : ℕ) : ℝ) ≤ (W.card : ℝ)) :
    θ ≤ heavyDensityFinite f := by
  unfold heavyDensityFinite
  rw [le_div_iff₀ (volume_pos (d := d) (L := L))]
  have h1 : ∑ W : Finset (Torus d L), f.heavyLaw W * (θ * ((L ^ d : ℕ) : ℝ)) ≤
      ∑ W : Finset (Torus d L), f.heavyLaw W * (W.card : ℝ) := by
    refine Finset.sum_le_sum fun W _ => ?_
    rcases (f.heavyLaw_nonneg W).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · exact mul_le_mul_of_nonneg_left (h W hpos) hpos.le
  rwa [← Finset.sum_mul, f.heavyLaw_sum, one_mul] at h1

/-- Proposition 6.1 for a leaf without contour, with no error term. -/
private theorem leaf_bound_of_payCount_zero (d : ℕ) (hd : 2 ≤ d) {s k L M : ℕ} (hk : 2 ≤ k)
    [NeZero L] [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hM : 20 ≤ M) (hMs : M + 2 ≤ s) (hdiv : levelSide s k ∣ L) (hL : 3 * levelSide s k ≤ L)
    (b : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1 / 16) (U : Repulsion) (T : ℝ) (hT : 0 < T) (μ μL : ℝ)
    (hcoex : phiE d L U T μ μL b s = phiH d L U T μ μL b s)
    (hk0 : 0 < k) (lam : Leaf d s k L) (hpay : payCount hk0 lam = 0) (f : State d L U)
    (hf : ∀ W : Finset (Torus d L), 0 < f.heavyLaw W → leafOf hk0 M b W = lam) :
    phiE d L U T μ μL b s * ((L ^ d : ℕ) : ℝ) ≤ freeEnergyFunc d L U T μ μL f := by
  have hspos : 0 < s := by omega
  have hL3 : 3 ≤ L := by
    have := levelSide_pos' hspos k
    omega
  rcases dichotomy_of_payCount_zero d hd hk hM hMs hdiv hL b hb0 hb1 hk0 lam hpay with hE | hH
  · have hg : heavyDensityFinite f ≤ 2 * b :=
      heavyDensity_le_of_support f (2 * b) fun W hW => hE W (hf W hW)
    have h1 := phiE_mul_le_restrictedFe hL3 U T hT μ μL b s f
    have h2 : restrictedFe d L U T μ μL b s f = freeEnergyFunc d L U T μ μL f := by
      unfold restrictedFe
      have hm : max 0 (heavyDensityFinite f - 3 * b) = 0 := max_eq_left (by linarith)
      rw [hm, mul_zero, add_zero]
    rwa [h2] at h1
  · have hg : 1 - 2 * b ≤ heavyDensityFinite f := by
      refine le_heavyDensity_of_support f (1 - 2 * b) fun W hW => ?_
      have h1 := hH W (hf W hW)
      have h2 : (Finset.univ \ W : Finset (Torus d L)).card + W.card = L ^ d := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W), card_torus]
      have h3 : (((Finset.univ \ W : Finset (Torus d L)).card : ℕ) : ℝ) + (W.card : ℝ) =
          ((L ^ d : ℕ) : ℝ) := by
        rw [← h2, Nat.cast_add]
      linarith
    have h1 := phiH_mul_le_restrictedFh hL3 U T hT μ μL b s f
    have h2 : restrictedFh d L U T μ μL b s f = freeEnergyFunc d L U T μ μL f := by
      unfold restrictedFh
      have hm : max 0 (1 - 3 * b - heavyDensityFinite f) = 0 := max_eq_left (by linarith)
      rw [hm, mul_zero, add_zero]
    rw [h2] at h1
    rwa [hcoex]

/-! ### The surface bound near the contour (Step 4 of Section 6) -/

/-- The site with offset `v` in the box whose lowest cube is `a`. -/
private def boxSite {d : ℕ} (L t : ℕ) {n : ℕ} (a : Torus d (L / t)) (v : Fin d → Fin n) :
    Torus d L :=
  fun j => (((a j).val * t + (v j).val : ℕ) : ZMod L)

/-- The cube with offset `δ` from the cube `a`. -/
private def cubeShift {d m : ℕ} (a : Torus d m) (δ : Fin d → Fin 2) : Torus d m :=
  fun j => (((a j).val + (δ j).val : ℕ) : ZMod m)

private theorem boxSite_val_div {d L t n : ℕ} (ht : t ∣ L) (ht0 : 0 < t)
    (a : Torus d (L / t)) (v : Fin d → Fin n) (j : Fin d) :
    (boxSite L t a v j).val / t = (((a j).val + (v j).val / t : ℕ) : ZMod (L / t)).val := by
  have hL : t * (L / t) = L := Nat.mul_div_cancel' ht
  have h1 : (boxSite L t a v j).val = ((a j).val * t + (v j).val) % L :=
    ZMod.val_natCast _ _
  have h2 : ((a j).val * t + (v j).val) % (t * (L / t)) / t =
      ((a j).val * t + (v j).val) / t % (L / t) := Nat.mod_mul_right_div_self _ _ _
  have h3 : ((a j).val * t + (v j).val) / t = (a j).val + (v j).val / t := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.add_comm]
  rw [hL, h3] at h2
  rw [h1, h2]
  exact (ZMod.val_natCast _ _).symm

private theorem boxSite_injective {d L t n : ℕ} (hn : n ≤ L) (a : Torus d (L / t)) :
    Function.Injective (boxSite L t a : (Fin d → Fin n) → Torus d L) := by
  intro v v' h
  funext j
  have h1 : (((a j).val * t + (v j).val : ℕ) : ZMod L) =
      (((a j).val * t + (v' j).val : ℕ) : ZMod L) := congrFun h j
  have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
  have h3 := Nat.ModEq.add_left_cancel' _ h2
  exact Fin.ext (h3.eq_of_lt_of_lt (lt_of_lt_of_le (v j).isLt hn)
    (lt_of_lt_of_le (v' j).isLt hn))

/-- Every site of a cube `a + δ` lies in the box of side `2 t` at `a`. -/
private theorem exists_boxSite_eq {d L t : ℕ} [NeZero L] (ht : t ∣ L) (ht0 : 0 < t)
    (a : Torus d (L / t)) (δ : Fin d → Fin 2) (x : Torus d L)
    (hx : x ∈ cubeSites L t (cubeShift a δ)) :
    ∃ v : Fin d → Fin (2 * t), boxSite L t a v = x := by
  have hx1 : ∀ j, (x j).val / t = ((a j).val + (δ j).val) % (L / t) := by
    intro j
    have h := (Finset.mem_filter.mp hx).2 j
    rw [h]
    exact ZMod.val_natCast _ _
  have hlt : ∀ j, (δ j).val * t + (x j).val % t < 2 * t := by
    intro j
    have h1 : (δ j).val ≤ 1 := Nat.le_of_lt_succ (δ j).isLt
    have h2 : (δ j).val * t ≤ 1 * t := Nat.mul_le_mul_right t h1
    have h3 : (x j).val % t < t := Nat.mod_lt _ ht0
    omega
  refine ⟨fun j => ⟨(δ j).val * t + (x j).val % t, hlt j⟩, ?_⟩
  funext j
  have hL : L / t * t = L := Nat.div_mul_cancel ht
  have h1 : ((a j).val + (δ j).val) % (L / t) ≡ (a j).val + (δ j).val [MOD L / t] :=
    Nat.mod_modEq _ _
  have h2 := (h1.mul_right' t).add_right ((x j).val % t)
  rw [hL, ← hx1 j] at h2
  have h3 : (x j).val / t * t + (x j).val % t = (x j).val := Nat.div_add_mod' _ _
  rw [h3] at h2
  have h4 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h2
  rw [ZMod.natCast_zmod_val] at h4
  rw [h4]
  show (((a j).val * t + ((δ j).val * t + (x j).val % t) : ℕ) : ZMod L) = _
  congr 1
  ring

private theorem torusAdj_boxSite {d L t n : ℕ} (a : Torus d (L / t)) (v v' : Fin d → Fin n)
    (h : cubeAdj v v') : torusAdj (boxSite L t a v) (boxSite L t a v') := by
  obtain ⟨j, h1, h2⟩ := h
  refine ⟨j, fun i hi => ?_, ?_⟩
  · show (((a i).val * t + (v i).val : ℕ) : ZMod L) = (((a i).val * t + (v' i).val : ℕ) : ZMod L)
    rw [h1 i hi]
  · rcases h2 with h2 | h2
    · left
      show (((a j).val * t + (v' j).val : ℕ) : ZMod L) =
        (((a j).val * t + (v j).val : ℕ) : ZMod L) + 1
      rw [← h2, ← Nat.add_assoc]
      exact Nat.cast_succ _
    · right
      show (((a j).val * t + (v j).val : ℕ) : ZMod L) =
        (((a j).val * t + (v' j).val : ℕ) : ZMod L) + 1
      rw [← h2, ← Nat.add_assoc]
      exact Nat.cast_succ _

private theorem torusLinfDist_cubeShift_le {d m : ℕ} [NeZero m] (a : Torus d m)
    (δ δ' : Fin d → Fin 2) : torusLinfDist (cubeShift a δ) (cubeShift a δ') ≤ 1 := by
  have hone : (1 : ZMod m).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  unfold torusLinfDist
  refine Finset.sup_le fun j _ => ?_
  have hsucc : ∀ y : ZMod m, zmodDist (y + 1) y ≤ 1 ∧ zmodDist y (y + 1) ≤ 1 := by
    intro y
    have h : y + 1 - y = 1 := by ring
    unfold zmodDist
    rw [h]
    exact ⟨(min_le_left _ _).trans hone, (min_le_right _ _).trans hone⟩
  have hself : ∀ y : ZMod m, zmodDist y y ≤ 1 := by
    intro y
    unfold zmodDist
    rw [sub_self, ZMod.val_zero]
    exact (min_le_left _ _).trans (Nat.zero_le _)
  have h1 : (δ j).val = 0 ∨ (δ j).val = 1 := by have := (δ j).isLt; omega
  have h2 : (δ' j).val = 0 ∨ (δ' j).val = 1 := by have := (δ' j).isLt; omega
  show zmodDist ((((a j).val + (δ j).val : ℕ) : ZMod m))
    ((((a j).val + (δ' j).val : ℕ) : ZMod m)) ≤ 1
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2]
  · exact hself _
  · rw [Nat.cast_add _ 1, Nat.cast_one, Nat.add_zero]
    exact (hsucc _).2
  · rw [Nat.cast_add _ 1, Nat.cast_one, Nat.add_zero]
    exact (hsucc _).1
  · exact hself _

private theorem exists_corner_of_gridNeighbor {d m : ℕ} [NeZero m] (q q' : Torus d m)
    (h : gridNeighbor q q') :
    ∃ (a : Torus d m) (δ δ' : Fin d → Fin 2), cubeShift a δ = q ∧ cubeShift a δ' = q' := by
  have h1 : ∀ j : Fin d, ∃ p : ZMod m × Fin 2 × Fin 2,
      ((p.1.val + p.2.1.val : ℕ) : ZMod m) = q j ∧
      ((p.1.val + p.2.2.val : ℕ) : ZMod m) = q' j := by
    intro j
    have h0 : ∀ y : ZMod m, ((y.val + (0 : Fin 2).val : ℕ) : ZMod m) = y := fun y =>
      ZMod.natCast_zmod_val y
    have hs : ∀ y : ZMod m, ((y.val + (1 : Fin 2).val : ℕ) : ZMod m) = y + 1 := by
      intro y
      have h2 : ((y.val + 1 : ℕ) : ZMod m) = (y.val : ZMod m) + 1 := Nat.cast_succ _
      rw [ZMod.natCast_zmod_val] at h2
      exact h2
    rcases h.2 j with h2 | h2 | h2
    · exact ⟨(q j, 0, 0), h0 _, (h0 _).trans h2.symm⟩
    · exact ⟨(q j, 0, 1), h0 _, (hs _).trans h2.symm⟩
    · exact ⟨(q' j, 1, 0), (hs _).trans h2.symm, h0 _⟩
  choose p hp using h1
  exact ⟨fun j => (p j).1, fun j => (p j).2.1, fun j => (p j).2.2,
    funext fun j => (hp j).1, funext fun j => (hp j).2⟩

/-- Relative isoperimetry in one box of side `2 t`. -/
private theorem box_bonds_ge {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c)
    (hiso : ∀ (m : ℕ), 1 ≤ m → ∀ A : Finset (Fin d → Fin m),
      c * ((min A.card (m ^ d - A.card) : ℕ) : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
        (((Finset.univ.product Finset.univ).filter fun p : (Fin d → Fin m) × (Fin d → Fin m) =>
          p.1 ∈ A ∧ p.2 ∉ A ∧ cubeAdj p.1 p.2).card : ℝ))
    {L t : ℕ} [NeZero L] (ht : t ∣ L) (ht0 : 0 < t) (h2t : 2 * t ≤ L)
    (W : Finset (Torus d L)) (a : Torus d (L / t)) (δ δ' : Fin d → Fin 2) (θ : ℝ) (hθ : 0 ≤ θ)
    (h1 : θ ≤ ((W ∩ cubeSites L t (cubeShift a δ)).card : ℝ))
    (h2 : θ ≤ ((cubeSites L t (cubeShift a δ') \ W).card : ℝ))
    (B : Finset (Torus d L × Torus d L))
    (hB : ∀ v v' : Fin d → Fin (2 * t), boxSite L t a v ∉ W → boxSite L t a v' ∈ W →
      torusAdj (boxSite L t a v) (boxSite L t a v') →
      (boxSite L t a v, boxSite L t a v') ∈ B) :
    c * θ ^ (((d : ℝ) - 1) / (d : ℝ)) ≤ (B.card : ℝ) := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : Finset (Fin d → Fin (2 * t)), ∀ v, v ∈ A ↔ boxSite L t a v ∈ W :=
    ⟨Finset.univ.filter fun v => boxSite L t a v ∈ W, fun v => by simp⟩
  have hA1 : (W ∩ cubeSites L t (cubeShift a δ)).card ≤ A.card := by
    refine le_trans (Finset.card_le_card ?_)
      (Finset.card_image_le (s := A) (f := boxSite L t a))
    intro x hx
    obtain ⟨hxW, hxq⟩ := Finset.mem_inter.mp hx
    obtain ⟨v, hv⟩ := exists_boxSite_eq ht ht0 a δ x hxq
    exact Finset.mem_image.mpr ⟨v, (hA v).mpr (by rw [hv]; exact hxW), hv⟩
  have hcard : Fintype.card (Fin d → Fin (2 * t)) = (2 * t) ^ d := by simp
  have hA2 : (cubeSites L t (cubeShift a δ') \ W).card ≤ (2 * t) ^ d - A.card := by
    rw [← hcard, ← Finset.card_compl]
    refine le_trans (Finset.card_le_card ?_)
      (Finset.card_image_le (s := Aᶜ) (f := boxSite L t a))
    intro x hx
    obtain ⟨hxq, hxW⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨v, hv⟩ := exists_boxSite_eq ht ht0 a δ' x hxq
    refine Finset.mem_image.mpr ⟨v, Finset.mem_compl.mpr fun hvA => hxW ?_, hv⟩
    rw [← hv]
    exact (hA v).mp hvA
  have hmin : θ ≤ ((min A.card ((2 * t) ^ d - A.card) : ℕ) : ℝ) := by
    rcases le_total A.card ((2 * t) ^ d - A.card) with hle | hle
    · rw [min_eq_left hle]
      exact h1.trans (Nat.cast_le.mpr hA1)
    · rw [min_eq_right hle]
      exact h2.trans (Nat.cast_le.mpr hA2)
  have hexp : 0 ≤ ((d : ℝ) - 1) / (d : ℝ) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact div_nonneg (by linarith) (by linarith)
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hθ hmin hexp) hc.le).trans ?_
  refine (hiso (2 * t) (by omega) A).trans ?_
  rw [Nat.cast_le]
  refine Finset.card_le_card_of_injOn (fun p => (boxSite L t a p.2, boxSite L t a p.1)) ?_ ?_
  · intro p hp
    obtain ⟨-, hp1, hp2, hp3⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    refine Finset.mem_coe.mpr (hB p.2 p.1 (fun h => hp2 ((hA _).mpr h)) ((hA _).mp hp1) ?_)
    refine torusAdj_boxSite a p.2 p.1 ?_
    obtain ⟨j, hj1, hj2⟩ := hp3
    exact ⟨j, fun i hi => (hj1 i hi).symm, hj2.symm⟩
  · intro p _ p' _ hpp
    have e1 := boxSite_injective h2t a (congrArg Prod.fst hpp)
    have e2 := boxSite_injective h2t a (congrArg Prod.snd hpp)
    exact Prod.ext e2 e1

/-- A site lies in the boxes of at most `2 ^ d` corners. -/
private theorem card_corners_le {d L t : ℕ} [NeZero L] [NeZero (L / t)] (ht : t ∣ L)
    (ht0 : 0 < t) (x : Torus d L) (S : Finset (Torus d (L / t)))
    (hS : ∀ a ∈ S, ∃ v : Fin d → Fin (2 * t), boxSite L t a v = x) : S.card ≤ 2 ^ d := by
  classical
  have hsub : S ⊆ (Finset.univ : Finset (Fin d → Fin 2)).image
      (fun δ j => (((x j).val / t : ℕ) : ZMod (L / t)) - (((δ j).val : ℕ) : ZMod (L / t))) := by
    intro a ha
    obtain ⟨v, hv⟩ := hS a ha
    refine Finset.mem_image.mpr
      ⟨fun j => ⟨(v j).val / t, Nat.div_lt_of_lt_mul (by
        have := (v j).isLt
        omega)⟩, Finset.mem_univ _, ?_⟩
    funext j
    show (((x j).val / t : ℕ) : ZMod (L / t)) - (((v j).val / t : ℕ) : ZMod (L / t)) = a j
    rw [← hv, boxSite_val_div ht ht0, ZMod.natCast_zmod_val, Nat.cast_add,
      ZMod.natCast_zmod_val, add_sub_cancel_right]
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2 : (Finset.univ : Finset (Fin d → Fin 2)).card = 2 ^ d := by simp
  rwa [h2] at h1

/-- The number of boundary bonds of `W` near the contour, for any cube kind that fits `W`. -/
private theorem surface_bound_of_kind {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c)
    (hiso : ∀ (m : ℕ), 1 ≤ m → ∀ A : Finset (Fin d → Fin m),
      c * ((min A.card (m ^ d - A.card) : ℕ) : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
        (((Finset.univ.product Finset.univ).filter fun p : (Fin d → Fin m) × (Fin d → Fin m) =>
          p.1 ∈ A ∧ p.2 ∉ A ∧ cubeAdj p.1 p.2).card : ℝ))
    {L t : ℕ} [NeZero L] [NeZero (L / t)] (ht : t ∣ L) (ht0 : 0 < t) (h2t : 2 * t ≤ L)
    (kind : Torus d (L / t) → BlockLabel) (W Z : Finset (Torus d L)) (θ : ℝ) (hθ : 0 ≤ θ)
    (hW : ∀ q ∈ contourCubes kind, kind q ≠ .e → θ ≤ ((W ∩ cubeSites L t q).card : ℝ))
    (hO : ∀ q ∈ contourCubes kind, kind q ≠ .h → θ ≤ ((cubeSites L t q \ W).card : ℝ))
    (hZ : ∀ (x : Torus d L) (q q' : Torus d (L / t)), q' ∈ contourCubes kind →
      x ∈ cubeSites L t q → torusLinfDist q q' ≤ 1 → x ∈ Z) :
    c * θ ^ (((d : ℝ) - 1) / (d : ℝ)) *
        (((Finset.univ.filter fun q => kind q = .n).card +
          ((Finset.univ.product Finset.univ).filter fun p : Torus d (L / t) × Torus d (L / t) =>
            gridNeighbor p.1 p.2 ∧ kind p.1 = .e ∧ kind p.2 = .h).card : ℕ) : ℝ) ≤
      ((2 ^ d * (1 + 2 ^ d * 2 ^ d) : ℕ) : ℝ) *
        ((Finset.univ.filter fun p : Torus d L × Torus d L =>
          p.1 ∉ W ∧ p.2 ∈ W ∧ torusAdj p.1 p.2 ∧ p.1 ∈ Z ∧ p.2 ∈ Z).card : ℝ) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (Torus d (L / t)), ∀ a, a ∈ S ↔
      ∃ δ δ' : Fin d → Fin 2, cubeShift a δ ∈ contourCubes kind ∧
        θ ≤ ((W ∩ cubeSites L t (cubeShift a δ)).card : ℝ) ∧
        θ ≤ ((cubeSites L t (cubeShift a δ') \ W).card : ℝ) :=
    ⟨Finset.univ.filter fun a => ∃ δ δ' : Fin d → Fin 2, cubeShift a δ ∈ contourCubes kind ∧
        θ ≤ ((W ∩ cubeSites L t (cubeShift a δ)).card : ℝ) ∧
        θ ≤ ((cubeSites L t (cubeShift a δ') \ W).card : ℝ), fun a => by simp⟩
  obtain ⟨B, hBdef⟩ : ∃ B : Finset (Torus d L × Torus d L),
      B = Finset.univ.filter fun p : Torus d L × Torus d L =>
        p.1 ∉ W ∧ p.2 ∈ W ∧ torusAdj p.1 p.2 ∧ p.1 ∈ Z ∧ p.2 ∈ Z := ⟨_, rfl⟩
  rw [← hBdef]
  have hcontour : ∀ q, q ∈ contourCubes kind ↔ kind q = .n ∨
      (kind q = .e ∧ ∃ q' : Torus d (L / t), gridNeighbor q q' ∧ kind q' = .h) ∨
      (kind q = .h ∧ ∃ q' : Torus d (L / t), gridNeighbor q q' ∧ kind q' = .e) := by
    intro q
    unfold contourCubes
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  -- the payment is at most a constant times the number of corners
  have hN : (Finset.univ.filter fun q => kind q = .n).card ≤ S.card := by
    refine Finset.card_le_card fun q hq => ?_
    have hqn : kind q = .n := (Finset.mem_filter.mp hq).2
    have hqC : q ∈ contourCubes kind := (hcontour q).mpr (Or.inl hqn)
    have h0 : cubeShift q (fun _ => 0) = q := funext fun j => ZMod.natCast_zmod_val (q j)
    refine (hS q).mpr ⟨fun _ => 0, fun _ => 0, ?_⟩
    rw [h0]
    exact ⟨hqC, hW q hqC (by rw [hqn]; exact BlockLabel.noConfusion),
      hO q hqC (by rw [hqn]; exact BlockLabel.noConfusion)⟩
  have hP : ((Finset.univ.product Finset.univ).filter
      fun p : Torus d (L / t) × Torus d (L / t) =>
        gridNeighbor p.1 p.2 ∧ kind p.1 = .e ∧ kind p.2 = .h).card ≤
      S.card * (2 ^ d * 2 ^ d) := by
    have hsub : ((Finset.univ.product Finset.univ).filter
        fun p : Torus d (L / t) × Torus d (L / t) =>
          gridNeighbor p.1 p.2 ∧ kind p.1 = .e ∧ kind p.2 = .h) ⊆
        (S ×ˢ ((Finset.univ : Finset (Fin d → Fin 2)) ×ˢ
          (Finset.univ : Finset (Fin d → Fin 2)))).image
          (fun r => (cubeShift r.1 r.2.1, cubeShift r.1 r.2.2)) := by
      intro p hp
      obtain ⟨-, hnb, hpe, hph⟩ := Finset.mem_filter.mp hp
      obtain ⟨a, δ, δ', h1, h2⟩ := exists_corner_of_gridNeighbor p.1 p.2 hnb
      have hnb' : gridNeighbor p.2 p.1 := by
        refine ⟨fun h => hnb.1 h.symm, fun j => ?_⟩
        rcases hnb.2 j with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      have hC1 : p.1 ∈ contourCubes kind :=
        (hcontour _).mpr (Or.inr (Or.inl ⟨hpe, p.2, hnb, hph⟩))
      have hC2 : p.2 ∈ contourCubes kind :=
        (hcontour _).mpr (Or.inr (Or.inr ⟨hph, p.1, hnb', hpe⟩))
      refine Finset.mem_image.mpr ⟨(a, δ, δ'), Finset.mem_product.mpr
        ⟨(hS a).mpr ⟨δ', δ, ?_⟩, Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, Prod.ext h1 h2⟩
      rw [h1, h2]
      exact ⟨hC2, hW _ hC2 (by rw [hph]; exact BlockLabel.noConfusion),
        hO _ hC1 (by rw [hpe]; exact BlockLabel.noConfusion)⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    have h2 : (Finset.univ : Finset (Fin d → Fin 2)).card = 2 ^ d := by simp
    rwa [Finset.card_product, Finset.card_product, h2] at h1
  -- every corner has many bonds in its box
  have hcorner : ∀ a ∈ S, c * θ ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
      ((B.filter fun p => ∃ v : Fin d → Fin (2 * t), boxSite L t a v = p.1).card : ℝ) := by
    intro a ha
    obtain ⟨δ, δ', hC, h1, h2⟩ := (hS a).mp ha
    refine box_bonds_ge hd hc hiso ht ht0 h2t W a δ δ' θ hθ h1 h2 _ ?_
    have hbZ : ∀ v : Fin d → Fin (2 * t), boxSite L t a v ∈ Z := by
      intro v
      have hlt : ∀ j, (v j).val / t < 2 := fun j => Nat.div_lt_of_lt_mul (by
        have := (v j).isLt
        omega)
      refine hZ _ (cubeShift a fun j => ⟨(v j).val / t, hlt j⟩) (cubeShift a δ) hC ?_
        (torusLinfDist_cubeShift_le _ _ _)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => boxSite_val_div ht ht0 a v j⟩
    intro v v' hv hv' hadj
    refine Finset.mem_filter.mpr ⟨?_, v, rfl⟩
    rw [hBdef]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hv', hadj, hbZ v, hbZ v'⟩
  -- double counting
  have hdouble : ∑ a ∈ S, (B.filter fun p => ∃ v : Fin d → Fin (2 * t),
      boxSite L t a v = p.1).card ≤ B.card * 2 ^ d := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, ← smul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun p _ => ?_
    rw [← Finset.card_filter]
    exact card_corners_le ht ht0 p.1 _ fun a ha => (Finset.mem_filter.mp ha).2
  have hsum : (S.card : ℝ) * (c * θ ^ (((d : ℝ) - 1) / (d : ℝ))) ≤
      (B.card : ℝ) * ((2 ^ d : ℕ) : ℝ) := by
    have h1 := Finset.sum_le_sum hcorner
    rw [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum] at h1
    refine h1.trans ?_
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr hdouble
  have hX : 0 ≤ c * θ ^ (((d : ℝ) - 1) / (d : ℝ)) := mul_nonneg hc.le (Real.rpow_nonneg hθ _)
  have hpay : (((Finset.univ.filter fun q => kind q = .n).card +
      ((Finset.univ.product Finset.univ).filter
        fun p : Torus d (L / t) × Torus d (L / t) =>
          gridNeighbor p.1 p.2 ∧ kind p.1 = .e ∧ kind p.2 = .h).card : ℕ) : ℝ) ≤
      ((S.card * (1 + 2 ^ d * 2 ^ d) : ℕ) : ℝ) := by
    refine Nat.cast_le.mpr ?_
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add hN hP
  refine (mul_le_mul_of_nonneg_left hpay hX).trans ?_
  have h2 : (0 : ℝ) ≤ ((1 + 2 ^ d * 2 ^ d : ℕ) : ℝ) := Nat.cast_nonneg _
  have h3 := mul_le_mul_of_nonneg_right hsum h2
  rw [Nat.cast_mul S.card, Nat.cast_mul (2 ^ d)]
  calc c * θ ^ (((d : ℝ) - 1) / (d : ℝ)) * ((S.card : ℝ) * ((1 + 2 ^ d * 2 ^ d : ℕ) : ℝ)) =
        (S.card : ℝ) * (c * θ ^ (((d : ℝ) - 1) / (d : ℝ))) *
          ((1 + 2 ^ d * 2 ^ d : ℕ) : ℝ) := by ring
    _ ≤ (B.card : ℝ) * ((2 ^ d : ℕ) : ℝ) * ((1 + 2 ^ d * 2 ^ d : ℕ) : ℝ) := h3
    _ = ((2 ^ d : ℕ) : ℝ) * ((1 + 2 ^ d * 2 ^ d : ℕ) : ℝ) * (B.card : ℝ) := by ring

private theorem pow_le_card_cubeSites {d L t : ℕ} [NeZero L] [NeZero (L / t)] (ht : t ∣ L)
    (ht0 : 0 < t) (q : Torus d (L / t)) : t ^ d ≤ (cubeSites L t q).card := by
  classical
  have htL : t ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) ht
  have h1 : (Finset.univ : Finset (Fin d → Fin t)).card = t ^ d := by simp
  rw [← h1]
  refine Finset.card_le_card_of_injOn (boxSite L t q) ?_
    fun v _ v' _ h => boxSite_injective htL q h
  intro v _
  refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩)
  rw [boxSite_val_div ht ht0, Nat.div_eq_of_lt (v j).isLt, Nat.add_zero, ZMod.natCast_zmod_val]

private theorem contourDist_le_of_mem {d m : ℕ} [NeZero m] (kind : Torus d m → BlockLabel)
    (q q' : Torus d m) (hq' : q' ∈ contourCubes kind) (r : ℕ) (h : torusLinfDist q q' ≤ r) :
    contourDist kind q ≤ (r : WithTop ℕ) := by
  have hne : (contourCubes kind).Nonempty := ⟨q', hq'⟩
  unfold contourDist
  dsimp only
  rw [dif_pos hne]
  refine WithTop.coe_le_coe.mpr (le_trans (Finset.min'_le _ _ ?_) h)
  exact Finset.mem_image_of_mem _ hq'

private theorem levelThresh_one (b : ℝ) : levelThresh b (0 + 1) = b := by
  unfold levelThresh
  have h : (1 : ℤ) - ((0 + 1 : ℕ) : ℤ) = 0 := by simp
  rw [h, zpow_zero]
  ring

/-- **Surface bound** (Step 4 of Section 6): a configuration of the leaf `lam` has many
    boundary bonds within distance `1` of the contour. -/
private theorem leaf_surface_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (b : ℝ), 0 < b → b ≤ 1 / 16 →
        ∀ (M s k L : ℕ) (_hk : 2 ≤ k) [NeZero L]
          [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))],
          20 ≤ M → M + 2 ≤ s → levelSide s k ∣ L → 3 * levelSide s k ≤ L →
          ∀ (hk0 : 0 < k) (lam : Leaf d s k L), ∃ Z : Finset (Torus d L),
            (∀ x ∈ Z, ∃ q : Torus d (L / levelSide s 1), x ∈ cubeSites L (levelSide s 1) q ∧
              @contourDist d (L / levelSide s 1) (hgrid ⟨0, hk0⟩) (leafCubeKind hk0 lam) q ≤
                ((1 : ℕ) : WithTop ℕ)) ∧
            ∀ W : Finset (Torus d L), leafOf hk0 M b W = lam →
              c₁ * (b ^ (((d : ℝ) - 1) / (d : ℝ))) * ((s ^ (d - 1) : ℕ) : ℝ) *
                  (payCount hk0 lam : ℝ) ≤
                ((Finset.univ.filter fun p : Torus d L × Torus d L =>
                  p.1 ∉ W ∧ p.2 ∈ W ∧ torusAdj p.1 p.2 ∧ p.1 ∈ Z ∧ p.2 ∈ Z).card : ℝ) := by
  classical
  obtain ⟨c, hc, hiso⟩ := discrete_cube_rel_isoperimetry d (by omega)
  have hA0 : (0 : ℝ) < ((2 ^ d * (1 + 2 ^ d * 2 ^ d) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by positivity)
  refine ⟨c / ((2 ^ d * (1 + 2 ^ d * 2 ^ d) : ℕ) : ℝ), div_pos hc hA0, ?_⟩
  intro b hb0 hb1 M s k L hk _ hgrid hM hMs hdiv hL hk0 lam
  haveI hne : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
  have hs0 : 0 < s := by omega
  have ht0 : 0 < levelSide s 1 := hs0
  have hdvd : ∀ j : ℕ, levelSide s 1 ∣ levelSide s (j + 1) := by
    intro j
    induction j with
    | zero => exact dvd_refl _
    | succ j ih =>
        have h2 : levelSide s (j + 1 + 1) = (levelSide s (j + 1)) ^ 2 := rfl
        rw [h2, pow_two]
        exact Dvd.dvd.mul_right ih _
  have hkk : k - 1 + 1 = k := by omega
  have h1k : levelSide s 1 ∣ levelSide s k := by
    have h := hdvd (k - 1)
    rwa [hkk] at h
  have ht : levelSide s 1 ∣ L := h1k.trans hdiv
  have h2t : 2 * levelSide s 1 ≤ L := by
    have h : levelSide s 1 ≤ levelSide s k := Nat.le_of_dvd (levelSide_pos' hs0 k) h1k
    omega
  refine ⟨Finset.univ.filter fun x => ∃ q : Torus d (L / levelSide s 1),
    x ∈ cubeSites L (levelSide s 1) q ∧
      contourDist (leafCubeKind hk0 lam) q ≤ ((1 : ℕ) : WithTop ℕ),
    fun x hx => (Finset.mem_filter.mp hx).2, ?_⟩
  intro W hW
  -- the kind of a cube near the contour is the label of the cube itself
  have hinv := (leaf_termination_invariants hd hk M hM hMs hdiv hL b hb0 hb1 W).1
  have hkind : ∀ q ∈ contourCubes (leafCubeKind hk0 lam),
      leafCubeKind hk0 lam q = blockLabelOf b W (⟨⟨0, hk0⟩, q⟩ : GridBlock d s k L) := by
    intro q hq
    have hself : torusLinfDist q q ≤ M := by
      unfold torusLinfDist
      refine Finset.sup_le fun j _ => ?_
      unfold zmodDist
      rw [sub_self, ZMod.val_zero]
      exact (min_le_left _ _).trans (Nat.zero_le _)
    have hdist : contourDist (leafCubeKind hk0 lam) q ≤ (M : WithTop ℕ) :=
      contourDist_le_of_mem _ q q hq M hself
    subst hW
    have hread := hinv q hdist
    have h1 : leafCubeKind hk0 (leafOf hk0 M b W) q =
        ((leafOf hk0 M b W).label (⟨⟨0, hk0⟩, q⟩ : GridBlock d s k L)).getD .n :=
      if_pos hread
    have h2 : (leafOf hk0 M b W).label (⟨⟨0, hk0⟩, q⟩ : GridBlock d s k L) =
        some (blockLabelOf b W (⟨⟨0, hk0⟩, q⟩ : GridBlock d s k L)) := if_pos hread
    rw [h1, h2]
    rfl
  -- densities in the contour cubes
  have hbs : ∀ q : Torus d (L / levelSide s 1),
      b * ((s ^ d : ℕ) : ℝ) ≤ b * ((cubeSites L (levelSide s 1) q).card : ℝ) := fun q =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (pow_le_card_cubeSites ht ht0 q)) hb0.le
  have hQ0 : ∀ q : Torus d (L / levelSide s 1),
      (0 : ℝ) < ((cubeSites L (levelSide s 1) q).card : ℝ) := fun q =>
    Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pow_pos ht0) (pow_le_card_cubeSites ht ht0 q))
  have hsplit : ∀ q : Torus d (L / levelSide s 1),
      ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ) +
        ((cubeSites L (levelSide s 1) q \ W).card : ℝ) =
        ((cubeSites L (levelSide s 1) q).card : ℝ) := by
    intro q
    rw [← Nat.cast_add, Finset.inter_comm, Finset.card_inter_add_card_sdiff]
  have hlab : ∀ q : Torus d (L / levelSide s 1),
      blockLabelOf b W (⟨⟨0, hk0⟩, q⟩ : GridBlock d s k L) =
        if ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ) /
            ((cubeSites L (levelSide s 1) q).card : ℝ) ≤ levelThresh b (0 + 1) then .e
        else if 1 - levelThresh b (0 + 1) ≤ ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ) /
            ((cubeSites L (levelSide s 1) q).card : ℝ) then .h
        else .n := fun q => rfl
  have hdW : ∀ q ∈ contourCubes (leafCubeKind hk0 lam), leafCubeKind hk0 lam q ≠ .e →
      b * ((s ^ d : ℕ) : ℝ) ≤ ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ) := by
    intro q hq hne'
    rw [hkind q hq, hlab q, levelThresh_one] at hne'
    refine (hbs q).trans ?_
    by_contra hlt
    exact hne' (if_pos ((div_le_iff₀ (hQ0 q)).mpr (not_le.mp hlt).le))
  have hdO : ∀ q ∈ contourCubes (leafCubeKind hk0 lam), leafCubeKind hk0 lam q ≠ .h →
      b * ((s ^ d : ℕ) : ℝ) ≤ ((cubeSites L (levelSide s 1) q \ W).card : ℝ) := by
    intro q hq hne'
    rw [hkind q hq, hlab q, levelThresh_one] at hne'
    refine (hbs q).trans ?_
    have hsp := hsplit q
    have hQ := hQ0 q
    by_contra hlt
    have hlt' := not_le.mp hlt
    have hbig : (1 - b) * ((cubeSites L (levelSide s 1) q).card : ℝ) ≤
        ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ) := by
      have e : (1 - b) * ((cubeSites L (levelSide s 1) q).card : ℝ) =
        ((cubeSites L (levelSide s 1) q).card : ℝ) -
          b * ((cubeSites L (levelSide s 1) q).card : ℝ) := by ring
      rw [e]
      linarith
    have hge : 1 - b ≤ ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ) /
        ((cubeSites L (levelSide s 1) q).card : ℝ) := (le_div_iff₀ hQ).mpr hbig
    refine hne' ?_
    rw [if_neg (fun h => absurd (hge.trans h) (by linarith)), if_pos hge]
  have main := surface_bound_of_kind (by omega) hc hiso ht ht0 h2t (leafCubeKind hk0 lam) W
    (Finset.univ.filter fun x => ∃ q : Torus d (L / levelSide s 1),
      x ∈ cubeSites L (levelSide s 1) q ∧
        contourDist (leafCubeKind hk0 lam) q ≤ ((1 : ℕ) : WithTop ℕ))
    (b * ((s ^ d : ℕ) : ℝ)) (mul_nonneg hb0.le (Nat.cast_nonneg _)) hdW hdO
    (fun x q q' hq' hx hqq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hx,
      contourDist_le_of_mem _ q q' hq' 1 hqq⟩)
  have hpow : (b * ((s ^ d : ℕ) : ℝ)) ^ (((d : ℝ) - 1) / (d : ℝ)) =
      b ^ (((d : ℝ) - 1) / (d : ℝ)) * ((s ^ (d - 1) : ℕ) : ℝ) := by
    have hs1 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hmul : (d : ℝ) * (((d : ℝ) - 1) / (d : ℝ)) = ((d - 1 : ℕ) : ℝ) := by
      rw [hd1]
      exact mul_div_cancel₀ _ hd0
    rw [Real.mul_rpow hb0.le (Nat.cast_nonneg _), Nat.cast_pow, Nat.cast_pow,
      ← Real.rpow_natCast (s : ℝ) d, ← Real.rpow_mul hs1, hmul, Real.rpow_natCast]
  rw [hpow] at main
  have hmain : c * (b ^ (((d : ℝ) - 1) / (d : ℝ)) * ((s ^ (d - 1) : ℕ) : ℝ)) *
      (payCount hk0 lam : ℝ) ≤ _ := main
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hA0]
  refine le_trans (le_of_eq ?_) (hmain.trans (le_of_eq (mul_comm _ _)))
  ring

/-! ### Localization of the free energy (Steps 1-3 of Section 6, algebraic part) -/

private theorem dm_diag_nonneg_reg {d L : ℕ} [NeZero L]
    {Γ : Matrix (Torus d L) (Torus d L) ℂ} (hΓ : IsOneParticleDM Γ) (x : Torus d L) :
    0 ≤ (Γ x x).re := by
  have h : (0 : ℂ) ≤ Γ x x := hΓ.1.diag_nonneg
  exact (Complex.le_def.mp h).1

private theorem dm_abs_re_le_reg {d L : ℕ} [NeZero L]
    {Γ : Matrix (Torus d L) (Torus d L) ℂ} (hΓ : IsOneParticleDM Γ) (x y : Torus d L) :
    |(Γ x y).re| ≤ ((Γ x x).re + (Γ y y).re) / 2 := by
  have hsym : (Γ y x).re = (Γ x y).re := by
    have h : star (Γ x y) = Γ y x := hΓ.1.isHermitian.apply y x
    rw [← h]
    exact Complex.conj_re _
  have hq : ∀ t : ℂ, 0 ≤ (Γ x x + Γ x y * t + (star t * (Γ y x + Γ y y * t))).re := by
    intro t
    have h1 := (hΓ.1.submatrix (![x, y] : Fin 2 → Torus d L)).dotProduct_mulVec_nonneg
      (![1, t] : Fin 2 → ℂ)
    have h2 := (Complex.le_def.mp h1).1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h2
  have h1 := hq 1
  have h2 := hq (-1)
  simp only [star_one, star_neg, mul_one, one_mul, mul_neg, neg_mul, Complex.add_re,
    Complex.neg_re] at h1 h2
  rw [hsym] at h1 h2
  rw [abs_le]
  constructor <;> linarith

private theorem binEnt_eq_binEntropy_reg : binEnt = Real.binEntropy := by
  funext u
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_eq_neg]
  unfold binEnt
  show -(u * Real.log u) - (1 - u) * Real.log (1 - u) =
    -(u * Real.log u) + -((1 - u) * Real.log (1 - u))
  ring

private theorem opBinEnt_le_log_two_reg {d L : ℕ} [NeZero L]
    {Γ : Matrix (Torus d L) (Torus d L) ℂ} (hΓ : IsOneParticleDM Γ) :
    ((algebraMap ℝ (Matrix (Torus d L) (Torus d L) ℂ) (Real.log 2)) - opBinEnt Γ).PosSemidef := by
  have hsa : IsSelfAdjoint Γ := hΓ.1.isHermitian
  have hcont : ContinuousOn binEnt (spectrum ℝ Γ) := by
    rw [binEnt_eq_binEntropy_reg]
    exact Real.binEntropy_continuous.continuousOn
  have hle : ∀ u ∈ spectrum ℝ Γ, binEnt u ≤ Real.log 2 := by
    intro u _
    rw [binEnt_eq_binEntropy_reg]
    exact Real.binEntropy_le_log_two
  unfold opBinEnt
  open scoped MatrixOrder in
  exact Matrix.le_iff.mp (cfc_le_algebraMap binEnt (Real.log 2) Γ hle hcont hsa)

private theorem binEnt_diag_le_reg {d L : ℕ} [NeZero L]
    {Γ : Matrix (Torus d L) (Torus d L) ℂ} (hΓ : IsOneParticleDM Γ) (x : Torus d L) :
    ((opBinEnt Γ) x x).re ≤ Real.log 2 := by
  have h2 : (0 : ℂ) ≤ ((algebraMap ℝ (Matrix (Torus d L) (Torus d L) ℂ) (Real.log 2)) -
      opBinEnt Γ) x x := (opBinEnt_le_log_two_reg hΓ).diag_nonneg
  have h3 : (0 : ℝ) ≤ ((algebraMap ℝ (Matrix (Torus d L) (Torus d L) ℂ) (Real.log 2)) x x).re -
      ((opBinEnt Γ) x x).re := (Complex.le_def.mp h2).1
  have h4 : ((algebraMap ℝ (Matrix (Torus d L) (Torus d L) ℂ) (Real.log 2)) x x).re =
      Real.log 2 := by
    rw [Matrix.algebraMap_matrix_apply, if_pos rfl]
    exact Complex.ofReal_re _
  rw [h4] at h3
  exact sub_nonneg.mp h3

private theorem torusAdj_symm_reg {d L : ℕ} {x y : Torus d L} (h : torusAdj x y) :
    torusAdj y x := by
  obtain ⟨j, h1, h2⟩ := h
  exact ⟨j, fun i hi => (h1 i hi).symm, h2.symm⟩

private theorem diagReal_conj_re_reg {d L : ℕ} [NeZero L] (p : Torus d L → ℝ)
    (Γ : Matrix (Torus d L) (Torus d L) ℂ) (x y : Torus d L) :
    ((diagReal p * Γ * diagReal p) x y).re = p x * p y * (Γ x y).re := by
  unfold diagReal
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem trace_re_eq_reg {d L : ℕ} [NeZero L] (G : Matrix (Torus d L) (Torus d L) ℂ) :
    G.trace.re = ∑ x : Torus d L, (G x x).re := by
  unfold Matrix.trace
  rw [Complex.re_sum]
  rfl

private theorem hopping_trace_re_reg {d L : ℕ} [NeZero L] (G : Matrix (Torus d L) (Torus d L) ℂ) :
    (hoppingMatrix d L * G).trace.re =
      ∑ x : Torus d L, ∑ y : Torus d L, if torusAdj x y then -(G y x).re else 0 := by
  rw [trace_re_eq_reg]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold hoppingMatrix
  split_ifs with h
  · simp
  · simp

/-- The electron energy written with real sums. -/
private theorem elecEnergy_eq_reg {d L : ℕ} [NeZero L] (U : Repulsion) (μ : ℝ)
    (W : Finset (Torus d L)) (G : Matrix (Torus d L) (Torus d L) ℂ) :
    elecEnergy U μ W G =
      (hoppingMatrix d L * G).trace.re - μ * ∑ x : Torus d L, (G x x).re +
        (match U with
          | .finite u => u
          | .infinite => 0) * ∑ x ∈ W, (G x x).re := by
  have h : ((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) * G).trace.re =
      (hoppingMatrix d L * G).trace.re - μ * ∑ x : Torus d L, (G x x).re := by
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, trace_re_eq_reg G]
  unfold elecEnergy
  rw [h]
  cases U with
  | finite u => rfl
  | infinite =>
      show _ + (0 : ℝ) = _ + (0 : ℝ) * _
      rw [zero_mul]

/-- The weight of the localization error at the site `x`. -/
private noncomputable def imsWeight {d L : ℕ} [NeZero L] (p q r : Torus d L → ℝ) (x : Torus d L) : ℝ :=
  ∑ y : Torus d L, if torusAdj x y then
    (p x - p y) ^ 2 + (q x - q y) ^ 2 + (r x - r y) ^ 2 else 0

/-- **Local IMS formula**: the localization error is weighted with the electron density. -/
private theorem ims_local {d L : ℕ} [NeZero L] (p q r : Torus d L → ℝ)
    (hsum : ∀ x, p x ^ 2 + q x ^ 2 + r x ^ 2 = 1)
    {Γ : Matrix (Torus d L) (Torus d L) ℂ} (hΓ : IsOneParticleDM Γ) :
    (hoppingMatrix d L * (diagReal p * Γ * diagReal p)).trace.re +
        (hoppingMatrix d L * (diagReal q * Γ * diagReal q)).trace.re +
        (hoppingMatrix d L * (diagReal r * Γ * diagReal r)).trace.re -
        (1 / 2) * ∑ x : Torus d L, (Γ x x).re * imsWeight p q r x ≤
      (hoppingMatrix d L * Γ).trace.re := by
  obtain ⟨S, hS⟩ : ∃ S : Torus d L → Torus d L → ℝ, ∀ x y, S x y =
      if torusAdj x y then (p x - p y) ^ 2 + (q x - q y) ^ 2 + (r x - r y) ^ 2 else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have hSsymm : ∀ x y, S x y = S y x := by
    intro x y
    rw [hS, hS]
    by_cases h : torusAdj x y
    · rw [if_pos h, if_pos (torusAdj_symm_reg h)]
      ring
    · rw [if_neg h, if_neg fun h' => h (torusAdj_symm_reg h')]
  have hw : ∀ x, imsWeight p q r x = ∑ y, S x y := by
    intro x
    unfold imsWeight
    exact Finset.sum_congr rfl fun y _ => (hS x y).symm
  have herr : (1 / 2) * ∑ x : Torus d L, (Γ x x).re * imsWeight p q r x =
      ∑ x : Torus d L, ∑ y : Torus d L, S x y * ((Γ x x).re + (Γ y y).re) / 4 := by
    have e1 : ∑ x : Torus d L, (Γ x x).re * imsWeight p q r x =
        ∑ x : Torus d L, ∑ y : Torus d L, S x y * (Γ x x).re := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hw, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => mul_comm _ _
    have e2 : ∑ x : Torus d L, ∑ y : Torus d L, S x y * (Γ y y).re =
        ∑ x : Torus d L, ∑ y : Torus d L, S x y * (Γ x x).re := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [hSsymm]
    have e3 : ∑ x : Torus d L, ∑ y : Torus d L, S x y * ((Γ x x).re + (Γ y y).re) / 4 =
        (∑ x : Torus d L, ∑ y : Torus d L, S x y * (Γ x x).re) / 4 +
          (∑ x : Torus d L, ∑ y : Torus d L, S x y * (Γ y y).re) / 4 := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [e3, e2, e1]
    ring
  rw [herr, hopping_trace_re_reg, hopping_trace_re_reg, hopping_trace_re_reg, hopping_trace_re_reg,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [hS, diagReal_conj_re_reg, diagReal_conj_re_reg, diagReal_conj_re_reg]
  split_ifs with h
  · obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (p x - p y) ^ 2 + (q x - q y) ^ 2 + (r x - r y) ^ 2 :=
      ⟨_, rfl⟩
    have hD0 : 0 ≤ D := by rw [hD]; positivity
    have hcross : p y * p x + q y * q x + r y * r x = 1 - D / 2 := by
      rw [hD]
      linear_combination (1 / 2) * hsum x + (1 / 2) * hsum y
    have habs := abs_le.mp (dm_abs_re_le_reg hΓ y x)
    have h1 := mul_le_mul_of_nonneg_left habs.2 hD0
    rw [← hD]
    have e : -(p y * p x * (Γ y x).re) + -(q y * q x * (Γ y x).re) +
        -(r y * r x * (Γ y x).re) = -((p y * p x + q y * q x + r y * r x) * (Γ y x).re) := by
      ring
    rw [e, hcross]
    linarith
  · simp

/-- Splitting of the electron energy along `p ^ 2 + q ^ 2 + r ^ 2 = 1`. -/
private theorem elecEnergy_split_reg {d L : ℕ} [NeZero L] (U : Repulsion) (μ : ℝ)
    (W : Finset (Torus d L)) (p q r : Torus d L → ℝ)
    (hsum : ∀ x, p x ^ 2 + q x ^ 2 + r x ^ 2 = 1)
    {Γ : Matrix (Torus d L) (Torus d L) ℂ} (hΓ : IsOneParticleDM Γ) :
    elecEnergy U μ W (diagReal p * Γ * diagReal p) +
        elecEnergy U μ W (diagReal q * Γ * diagReal q) +
        elecEnergy U μ W (diagReal r * Γ * diagReal r) -
        (1 / 2) * ∑ x : Torus d L, (Γ x x).re * imsWeight p q r x ≤
      elecEnergy U μ W Γ := by
  have hS : ∀ S : Finset (Torus d L), ∑ x ∈ S, (Γ x x).re =
      ∑ x ∈ S, ((diagReal p * Γ * diagReal p) x x).re +
        ∑ x ∈ S, ((diagReal q * Γ * diagReal q) x x).re +
        ∑ x ∈ S, ((diagReal r * Γ * diagReal r) x x).re := by
    intro S
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [diagReal_conj_re_reg, diagReal_conj_re_reg, diagReal_conj_re_reg]
    linear_combination (-(Γ x x).re) * hsum x
  have h := ims_local p q r hsum hΓ
  rw [elecEnergy_eq_reg, elecEnergy_eq_reg, elecEnergy_eq_reg, elecEnergy_eq_reg, hS Finset.univ, hS W]
  linarith

/-- The interior `A°` of a heavy region, as in `localFh`. -/
private noncomputable def heavyInterior {d L : ℕ} [NeZero L] (A : Finset (Torus d L)) :
    Finset (Torus d L) :=
  if A = Finset.univ then Finset.univ else Finset.univ.filter fun x => 2 ≤ distToComp A x

private noncomputable def indR {d L : ℕ} (B : Finset (Torus d L)) (x : Torus d L) : ℝ :=
  if x ∈ B then 1 else 0

private theorem indR_sq {d L : ℕ} (B : Finset (Torus d L)) (x : Torus d L) :
    indR B x ^ 2 = indR B x := by
  unfold indR
  split_ifs <;> norm_num

private theorem projMatrix_eq_diagReal_reg {d L : ℕ} (B : Finset (Torus d L)) :
    projMatrix B = diagReal (indR B) := by
  unfold projMatrix diagReal indR
  congr 1
  funext x
  split_ifs <;> simp

private theorem sum_mul_indR_reg {d L : ℕ} [NeZero L] (W A : Finset (Torus d L)) :
    ∑ x ∈ W, indR A x = ((W ∩ A).card : ℝ) := by
  unfold indR
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- What remains of one configuration `W` outside the two regions. -/
private noncomputable def layerRest {d L : ℕ} [NeZero L] (U : Repulsion) (μ μL : ℝ)
    (φ ψ : Torus d L → ℝ) (A W : Finset (Torus d L))
    (Γ : Matrix (Torus d L) (Torus d L) ℂ) : ℝ :=
  elecEnergy U μ W (diagReal ψ * Γ * diagReal ψ) -
    μL * ∑ x ∈ W, (1 - φ x ^ 2 - indR A x) -
    (1 / 2) * ∑ x : Torus d L, (Γ x x).re * imsWeight φ (indR (heavyInterior A)) ψ x

private theorem config_split {d L : ℕ} [NeZero L] (U : Repulsion) (T : ℝ) (hT : 0 < T)
    (μ μL : ℝ) (φ ψ : Torus d L → ℝ) (A W : Finset (Torus d L))
    (hsum : ∀ x, φ x ^ 2 + indR (heavyInterior A) x + ψ x ^ 2 = 1)
    {Γ : Matrix (Torus d L) (Torus d L) ℂ} (hΓ : IsOneParticleDM Γ) :
    (elecEnergy U μ W (diagReal φ * Γ * diagReal φ) -
          T * ((diagReal φ * opBinEnt Γ * diagReal φ).trace).re - μL * ∑ x ∈ W, (φ x) ^ 2) +
        (elecEnergy U μ W (projMatrix (heavyInterior A) * Γ * projMatrix (heavyInterior A)) -
          T * ((projMatrix (heavyInterior A) * opBinEnt Γ).trace).re -
          μL * ((W ∩ A).card : ℝ)) +
        layerRest U μ μL φ ψ A W Γ - T * Real.log 2 * ∑ x : Torus d L, ψ x ^ 2 ≤
      elecEnergy U μ W Γ - T * trBinEnt Γ - μL * (W.card : ℝ) := by
  have h1 := elecEnergy_split_reg U μ W φ (indR (heavyInterior A)) ψ
    (fun x => by rw [indR_sq]; exact hsum x) hΓ
  have hent : trBinEnt Γ ≤ ((diagReal φ * opBinEnt Γ * diagReal φ).trace).re +
      ((projMatrix (heavyInterior A) * opBinEnt Γ).trace).re +
      Real.log 2 * ∑ x : Torus d L, ψ x ^ 2 := by
    unfold trBinEnt
    rw [trace_re_eq_reg, trace_re_eq_reg, trace_re_eq_reg, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have e : ((projMatrix (heavyInterior A) * opBinEnt Γ) x x).re =
        indR (heavyInterior A) x * ((opBinEnt Γ) x x).re := by
      rw [projMatrix_eq_diagReal_reg]
      unfold diagReal
      rw [Matrix.diagonal_mul, Complex.re_ofReal_mul]
    rw [diagReal_conj_re_reg, e]
    have h2 := mul_le_mul_of_nonneg_left (binEnt_diag_le_reg hΓ x) (sq_nonneg (ψ x))
    have h3 : ((opBinEnt Γ) x x).re = φ x * φ x * ((opBinEnt Γ) x x).re +
        indR (heavyInterior A) x * ((opBinEnt Γ) x x).re +
        ψ x ^ 2 * ((opBinEnt Γ) x x).re := by
      linear_combination (-((opBinEnt Γ) x x).re) * hsum x
    linarith
  have hcard : (W.card : ℝ) = ∑ x ∈ W, (φ x) ^ 2 + ((W ∩ A).card : ℝ) +
      ∑ x ∈ W, (1 - φ x ^ 2 - indR A x) := by
    rw [← sum_mul_indR_reg, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have e : ∀ x ∈ W, φ x ^ 2 + indR A x + (1 - φ x ^ 2 - indR A x) = 1 := fun x _ => by ring
    rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h4 := mul_le_mul_of_nonneg_left hent hT.le
  unfold layerRest
  rw [hcard, projMatrix_eq_diagReal_reg]
  rw [projMatrix_eq_diagReal_reg] at h4
  linarith

/-- Sites that belong neither to the support of `φ` nor to `A`. -/
private noncomputable def restSites {d L : ℕ} [NeZero L] (φ : Torus d L → ℝ)
    (A : Finset (Torus d L)) : Finset (Torus d L) :=
  Finset.univ \ ((Finset.univ.filter fun x => φ x ≠ 0) ∪ A)

private theorem entropy_split_reg {d L : ℕ} [NeZero L] {U : Repulsion} (f : State d L U)
    (φ : Torus d L → ℝ) (A : Finset (Torus d L)) :
    shannonEnt f.heavyLaw ≤
      shannonEnt (marginalLaw f.heavyLaw (Finset.univ.filter fun x => φ x ≠ 0)) +
        shannonEnt (marginalLaw f.heavyLaw A) + Real.log 2 * ((restSites φ A).card : ℝ) := by
  have h := shannonEnt_subadd_cover f.heavyLaw f.heavyLaw_nonneg f.heavyLaw_sum
    (![Finset.univ.filter fun x => φ x ≠ 0, A, restSites φ A] :
      Fin 3 → Finset (Torus d L)) (fun x => by
      by_cases h1 : x ∈ (Finset.univ.filter fun x => φ x ≠ 0)
      · exact ⟨0, h1⟩
      · by_cases h2 : x ∈ A
        · exact ⟨1, h2⟩
        · refine ⟨2, ?_⟩
          show x ∈ restSites φ A
          unfold restSites
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h3 =>
            (Finset.mem_union.mp h3).elim h1 h2⟩)
  have h2 := (shannonEnt_bounds f.heavyLaw f.heavyLaw_nonneg f.heavyLaw_sum
    (restSites φ A)).2
  rw [Fin.sum_univ_three] at h
  have h3 : shannonEnt f.heavyLaw ≤
      shannonEnt (marginalLaw f.heavyLaw (Finset.univ.filter fun x => φ x ≠ 0)) +
        shannonEnt (marginalLaw f.heavyLaw A) +
        shannonEnt (marginalLaw f.heavyLaw (restSites φ A)) := h
  linarith

/-- **Localization of the free energy** into an electron region, a heavy region and the rest. -/
private theorem freeEnergy_split {d L : ℕ} [NeZero L] {U : Repulsion} (T : ℝ) (hT : 0 < T)
    (μ μL : ℝ) (f : State d L U) (φ ψ : Torus d L → ℝ) (A : Finset (Torus d L))
    (hsum : ∀ x, φ x ^ 2 + indR (heavyInterior A) x + ψ x ^ 2 = 1) :
    localFe d L U T μ μL φ f + localFh d L U T μ μL A f +
        ∑ W : Finset (Torus d L), f.heavyLaw W * layerRest U μ μL φ ψ A W (f.dm W) -
        T * Real.log 2 * (∑ x : Torus d L, ψ x ^ 2 + ((restSites φ A).card : ℝ)) ≤
      freeEnergyFunc d L U T μ μL f := by
  have h1 : ∑ W : Finset (Torus d L), f.heavyLaw W *
      ((elecEnergy U μ W (diagReal φ * f.dm W * diagReal φ) -
          T * ((diagReal φ * opBinEnt (f.dm W) * diagReal φ).trace).re -
          μL * ∑ x ∈ W, (φ x) ^ 2) +
        (elecEnergy U μ W
            (projMatrix (heavyInterior A) * f.dm W * projMatrix (heavyInterior A)) -
          T * ((projMatrix (heavyInterior A) * opBinEnt (f.dm W)).trace).re -
          μL * ((W ∩ A).card : ℝ)) +
        layerRest U μ μL φ ψ A W (f.dm W) - T * Real.log 2 * ∑ x : Torus d L, ψ x ^ 2) ≤
      ∑ W : Finset (Torus d L), f.heavyLaw W *
        (elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) - μL * (W.card : ℝ)) :=
    Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left
      (config_split U T hT μ μL φ ψ A W hsum (f.dm_admissible W).1) (f.heavyLaw_nonneg W)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1
  rw [← Finset.sum_mul, f.heavyLaw_sum, one_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left (entropy_split_reg f φ A) hT.le
  have e1 : localFe d L U T μ μL φ f =
      (∑ W : Finset (Torus d L), f.heavyLaw W *
        (elecEnergy U μ W (diagReal φ * f.dm W * diagReal φ) -
          T * ((diagReal φ * opBinEnt (f.dm W) * diagReal φ).trace).re -
          μL * ∑ x ∈ W, (φ x) ^ 2)) -
      T * shannonEnt (marginalLaw f.heavyLaw (Finset.univ.filter fun x => φ x ≠ 0)) := rfl
  have e2 : localFh d L U T μ μL A f =
      (∑ W : Finset (Torus d L), f.heavyLaw W *
        (elecEnergy U μ W
            (projMatrix (heavyInterior A) * f.dm W * projMatrix (heavyInterior A)) -
          T * ((projMatrix (heavyInterior A) * opBinEnt (f.dm W)).trace).re -
          μL * ((W ∩ A).card : ℝ))) - T * shannonEnt (marginalLaw f.heavyLaw A) := rfl
  rw [e1, e2]
  unfold freeEnergyFunc
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

/-- The surface terms of the rest: the gain at a boundary bond `x ∉ W`, `y ∈ W` is
    `ψ x ^ 4 - ψ x ^ 2 / 2`, which is `1 / 2` where `ψ = 1`. -/
private noncomputable def bondGain {d L : ℕ} [NeZero L] (ψ : Torus d L → ℝ)
    (W : Finset (Torus d L)) : ℝ :=
  ∑ x : Torus d L, ∑ y : Torus d L,
    if x ∉ W ∧ y ∈ W ∧ torusAdj x y then ψ x ^ 4 - ψ x ^ 2 / 2 else 0

private theorem bonds_le_torusGradSq {d L : ℕ} [NeZero L] (ψ : Torus d L → ℝ)
    (W : Finset (Torus d L)) :
    ∑ x : Torus d L, ∑ y : Torus d L,
        (if x ∉ W ∧ y ∈ W ∧ torusAdj x y then ψ x ^ 4 else 0) ≤
      torusGradSq (fun x => if x ∉ W then (ψ x) ^ 2 else 0) := by
  obtain ⟨g, hg⟩ : ∃ g : Torus d L → Torus d L → ℝ, ∀ x y, g x y =
      if x ∉ W ∧ y ∈ W ∧ torusAdj x y then ψ x ^ 4 else 0 := ⟨_, fun _ _ => rfl⟩
  have e1 : ∑ x : Torus d L, ∑ y : Torus d L, g x y =
      (1 / 2) * ∑ x : Torus d L, ∑ y : Torus d L, (g x y + g y x) := by
    have e2 : ∑ x : Torus d L, ∑ y : Torus d L, g y x =
        ∑ x : Torus d L, ∑ y : Torus d L, g x y := Finset.sum_comm
    simp only [Finset.sum_add_distrib]
    rw [e2]
    ring
  simp only [← hg]
  rw [e1]
  unfold torusGradSq
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum fun y _ => ?_) (by norm_num)
  rw [hg, hg]
  by_cases hadj : torusAdj x y
  · have hadj' := torusAdj_symm_reg hadj
    by_cases hx : x ∈ W <;> by_cases hy : y ∈ W <;> simp [hx, hy, hadj, hadj'] <;>
      first
        | positivity
        | exact le_of_eq (by ring)
  · have hadj' : ¬ torusAdj y x := fun h => hadj (torusAdj_symm_reg h)
    simp [hadj, hadj']

/-- Lemma 2.2 for the rest, with the `U`-terms absorbed for `U ≥ U₀`. -/
private theorem rest_energy_ge (d : ℕ) (hd : 2 ≤ d) (K : Set ℝ) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ))) :
    ∃ c C U₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < U₀ ∧
      ∀ μ ∈ K, ∀ U : Repulsion, U.ge U₀ → ∀ (L : ℕ) [NeZero L], 3 ≤ L →
        ∀ (W : Finset (Torus d L)) (ψ : Torus d L → ℝ), (∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) →
          ∀ Γ : Matrix (Torus d L) (Torus d L) ℂ, AdmissibleDM U W Γ →
            -freePressureZero d μ * (∑ x : Torus d L, if x ∉ W then ψ x ^ 2 else 0) +
                c * bondGain ψ W + (1 / 2) * ∑ x ∈ W, ψ x ^ 2 * (Γ x x).re -
                C * ((L ^ (d - 1) : ℕ) : ℝ) ≤
              elecEnergy U μ W (diagReal ψ * Γ * diagReal ψ) := by
  obtain ⟨c, C, hc, hC, H⟩ := lemma_2_2 d hd K hK_comp hK_sub
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  refine ⟨c, C, max (16 * (d : ℝ)) (16 * (d : ℝ) / c), hc, hC,
    lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
  intro μ hμ U hU L _ hL W ψ hψ Γ hΓ
  have h1 := H μ hμ U (repulsion_ge_mono (le_max_left _ _) hU) L hL W ψ hψ Γ hΓ
  obtain ⟨B4, hB4⟩ : ∃ B4 : ℝ, B4 = ∑ x : Torus d L, ∑ y : Torus d L,
      (if x ∉ W ∧ y ∈ W ∧ torusAdj x y then ψ x ^ 4 else 0) := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ B2 : ℝ, B2 = ∑ x : Torus d L, ∑ y : Torus d L,
      (if x ∉ W ∧ y ∈ W ∧ torusAdj x y then (ψ x) ^ 2 else 0) := ⟨_, rfl⟩
  have hgain : bondGain ψ W = B4 - B2 / 2 := by
    rw [hB4, hB2, Finset.sum_div, ← Finset.sum_sub_distrib]
    unfold bondGain
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  have hgrad : B4 ≤ torusGradSq (fun x => if x ∉ W then (ψ x) ^ 2 else 0) := by
    rw [hB4]
    exact bonds_le_torusGradSq ψ W
  have hgrad' := mul_le_mul_of_nonneg_left hgrad hc.le
  have hB20 : 0 ≤ B2 := by
    rw [hB2]
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    split_ifs
    · exact sq_nonneg _
    · exact le_refl _
  have hΓ0 : 0 ≤ ∑ x ∈ W, ψ x ^ 2 * (Γ x x).re :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (dm_diag_nonneg_reg hΓ.1 x)
  rw [hgain]
  cases U with
  | finite u =>
      have hu1 : 16 * (d : ℝ) ≤ u := (le_max_left _ _).trans hU
      have hu2 : 16 * (d : ℝ) / c ≤ u := (le_max_right _ _).trans hU
      have hu0 : 0 < u := by linarith
      have h8 : 8 * (d : ℝ) / u ≤ c / 2 := by
        rw [div_le_iff₀ hu0]
        rw [div_le_iff₀ hc] at hu2
        linarith
      have h9 := mul_le_mul_of_nonneg_right h8 hB20
      have h10 : (1 / 2) * ∑ x ∈ W, ψ x ^ 2 * (Γ x x).re ≤
          (u / 2) * ∑ x ∈ W, ψ x ^ 2 * (Γ x x).re :=
        mul_le_mul_of_nonneg_right (by linarith) hΓ0
      have h11 : -freePressureZero d μ * (∑ x : Torus d L, if x ∉ W then ψ x ^ 2 else 0) +
          c * torusGradSq (fun x => if x ∉ W then (ψ x) ^ 2 else 0) +
          (-(8 * (d : ℝ) / u) * B2 + (u / 2) * ∑ x ∈ W, ψ x ^ 2 * (Γ x x).re) -
          C * ((L ^ (d - 1) : ℕ) : ℝ) ≤
            elecEnergy (.finite u) μ W (diagReal ψ * Γ * diagReal ψ) := by
        rw [hB2]
        exact h1
      linarith
  | infinite =>
      have h10 : ∑ x ∈ W, ψ x ^ 2 * (Γ x x).re = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [hΓ.2 rfl x hx x, Complex.zero_re, mul_zero]
      have h11 : -freePressureZero d μ * (∑ x : Torus d L, if x ∉ W then ψ x ^ 2 else 0) +
          c * torusGradSq (fun x => if x ∉ W then (ψ x) ^ 2 else 0) + 0 -
          C * ((L ^ (d - 1) : ℕ) : ℝ) ≤
            elecEnergy .infinite μ W (diagReal ψ * Γ * diagReal ψ) := h1
      have h12 := mul_nonneg hc.le hB20
      rw [h10]
      linarith

/-- The classical (operator-free up to the density `Γ x x`) lower bound for the rest. -/
private noncomputable def restBound {d L : ℕ} [NeZero L] (c μ μL : ℝ)
    (φ ψ : Torus d L → ℝ) (A W : Finset (Torus d L))
    (Γ : Matrix (Torus d L) (Torus d L) ℂ) : ℝ :=
  -freePressureZero d μ * (∑ x : Torus d L, if x ∉ W then ψ x ^ 2 else 0) -
    μL * ∑ x ∈ W, (1 - φ x ^ 2 - indR A x) +
    c * bondGain ψ W + (1 / 2) * ∑ x ∈ W, ψ x ^ 2 * (Γ x x).re -
    (1 / 2) * ∑ x : Torus d L, (Γ x x).re * imsWeight φ (indR (heavyInterior A)) ψ x

/-- **Localized lower bound of the free energy** (Steps 1-3 of Section 6 before the choice of
    the regions). -/
private theorem freeEnergy_ge_regions (d : ℕ) (hd : 2 ≤ d) (K : Set ℝ) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ))) :
    ∃ c C U₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < U₀ ∧
      ∀ μ ∈ K, ∀ U : Repulsion, U.ge U₀ → ∀ (L : ℕ) [NeZero L], 3 ≤ L →
        ∀ (T : ℝ), 0 < T → ∀ (μL : ℝ) (f : State d L U) (φ ψ : Torus d L → ℝ)
          (A : Finset (Torus d L)), (∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) →
          (∀ x, φ x ^ 2 + indR (heavyInterior A) x + ψ x ^ 2 = 1) →
          localFe d L U T μ μL φ f + localFh d L U T μ μL A f +
              ∑ W : Finset (Torus d L), f.heavyLaw W * restBound c μ μL φ ψ A W (f.dm W) -
              T * Real.log 2 * (∑ x : Torus d L, ψ x ^ 2 + ((restSites φ A).card : ℝ)) -
              C * ((L ^ (d - 1) : ℕ) : ℝ) ≤
            freeEnergyFunc d L U T μ μL f := by
  obtain ⟨c, C, U₀, hc, hC, hU₀, H⟩ := rest_energy_ge d hd K hK_comp hK_sub
  refine ⟨c, C, U₀, hc, hC, hU₀, ?_⟩
  intro μ hμ U hU L _ hL T hT μL f φ ψ A hψ hsum
  have h1 := freeEnergy_split T hT μ μL f φ ψ A hsum
  have h2 : ∑ W : Finset (Torus d L), f.heavyLaw W *
      (restBound c μ μL φ ψ A W (f.dm W) - C * ((L ^ (d - 1) : ℕ) : ℝ)) ≤
      ∑ W : Finset (Torus d L), f.heavyLaw W * layerRest U μ μL φ ψ A W (f.dm W) := by
    refine Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left ?_ (f.heavyLaw_nonneg W)
    have h3 := H μ hμ U hU L hL W ψ hψ (f.dm W) (f.dm_admissible W)
    unfold restBound layerRest
    linarith
  simp only [mul_sub, Finset.sum_sub_distrib] at h2
  rw [← Finset.sum_mul, f.heavyLaw_sum, one_mul] at h2
  linarith

private theorem heavyInterior_subset {d L : ℕ} [NeZero L] (A : Finset (Torus d L)) :
    heavyInterior A ⊆ A := by
  intro x hx
  unfold heavyInterior at hx
  split_ifs at hx with h
  · rw [h]
    exact Finset.mem_univ _
  · by_contra hxA
    have h2 : 2 ≤ distToComp A x := (Finset.mem_filter.mp hx).2
    have hxc : x ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxA⟩
    have h0 : torusLinfDist x x = 0 := by
      refine Nat.le_zero.mp ?_
      unfold torusLinfDist
      refine Finset.sup_le fun j _ => ?_
      unfold zmodDist
      rw [sub_self, ZMod.val_zero]
      exact min_le_left _ _
    have h3 : distToComp A x ≤ 0 := by
      unfold distToComp
      rw [dif_pos ⟨x, hxc⟩]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x, hxc, h0⟩)
    omega

/-- The bulk terms of the rest are at least `Φ` times its volume. -/
private theorem restBound_ge {d L : ℕ} [NeZero L] (c μ μL Φ η : ℝ) (φ ψ : Torus d L → ℝ)
    (A W : Finset (Torus d L)) (Γ : Matrix (Torus d L) (Torus d L) ℂ) (hη : 0 ≤ η)
    (hφA : ∀ x ∈ A, φ x = 0)
    (hsum : ∀ x, φ x ^ 2 + indR (heavyInterior A) x + ψ x ^ 2 = 1)
    (hΦ : Φ ≤ -μL) (hμL : |μL - freePressureZero d μ| ≤ η) :
    Φ * (((L ^ d : ℕ) : ℝ) - ∑ x : Torus d L, φ x ^ 2 - (A.card : ℝ)) -
        η * ∑ x : Torus d L, ψ x ^ 2 -
        |freePressureZero d μ| * ((((A \ heavyInterior A) \ W).card : ℕ) : ℝ) +
        c * bondGain ψ W + (1 / 2) * ∑ x ∈ W, ψ x ^ 2 * (Γ x x).re -
        (1 / 2) * ∑ x : Torus d L, (Γ x x).re * imsWeight φ (indR (heavyInterior A)) ψ x ≤
      restBound c μ μL φ ψ A W Γ := by
  have hvol : ((L ^ d : ℕ) : ℝ) - ∑ x : Torus d L, φ x ^ 2 - (A.card : ℝ) =
      ∑ x : Torus d L, (1 - φ x ^ 2 - indR A x) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_mul_indR_reg, Finset.univ_inter,
      Finset.sum_const, card_torus, nsmul_eq_mul, mul_one]
  have hW : ∑ x ∈ W, (1 - φ x ^ 2 - indR A x) =
      ∑ x : Torus d L, if x ∈ W then (1 - φ x ^ 2 - indR A x) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hcard : ((((A \ heavyInterior A) \ W).card : ℕ) : ℝ) =
      ∑ x : Torus d L, if x ∈ (A \ heavyInterior A) \ W then (1 : ℝ) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hmain : Φ * ∑ x : Torus d L, (1 - φ x ^ 2 - indR A x) -
        η * ∑ x : Torus d L, ψ x ^ 2 -
        |freePressureZero d μ| *
          (∑ x : Torus d L, if x ∈ (A \ heavyInterior A) \ W then (1 : ℝ) else 0) ≤
      -freePressureZero d μ * (∑ x : Torus d L, if x ∉ W then ψ x ^ 2 else 0) -
        μL * ∑ x : Torus d L, (if x ∈ W then (1 - φ x ^ 2 - indR A x) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hs := hsum x
    have hψ0 := sq_nonneg (ψ x)
    have hp := abs_le.mp hμL
    have hp1 := neg_abs_le (freePressureZero d μ)
    have hp2 := le_abs_self (freePressureZero d μ)
    by_cases hxA : x ∈ A
    · have hφ0 := hφA x hxA
      have e1 : indR A x = 1 := if_pos hxA
      by_cases hxI : x ∈ heavyInterior A
      · have e2 : indR (heavyInterior A) x = 1 := if_pos hxI
        rw [hφ0, e2] at hs
        have hψ : ψ x ^ 2 = 0 := by linarith
        rw [hφ0, e1, hψ]
        simp [hxI]
      · have e2 : indR (heavyInterior A) x = 0 := if_neg hxI
        rw [hφ0, e2] at hs
        have hψ : ψ x ^ 2 = 1 := by linarith
        rw [hφ0, e1, hψ]
        by_cases hxW : x ∈ W
        · simp [hxA, hxI, hxW, hη]
        · simp only [Finset.mem_sdiff, hxA, hxI, hxW, not_false_eq_true, and_true, if_true,
            if_false]
          linarith
    · have hxI : x ∉ heavyInterior A := fun h => hxA (heavyInterior_subset A h)
      have e1 : indR A x = 0 := if_neg hxA
      have e2 : indR (heavyInterior A) x = 0 := if_neg hxI
      rw [e2] at hs
      have hv : 1 - φ x ^ 2 - indR A x = ψ x ^ 2 := by rw [e1]; linarith
      rw [hv]
      by_cases hxW : x ∈ W
      · simp only [Finset.mem_sdiff, hxA, hxW, false_and, not_true_eq_false, if_true, if_false]
        have h1 := mul_le_mul_of_nonneg_right hΦ hψ0
        have h2 := mul_nonneg hη hψ0
        linarith
      · simp only [Finset.mem_sdiff, hxA, hxW, false_and, not_false_eq_true, if_true, if_false]
        have h1 := mul_le_mul_of_nonneg_right (show Φ - η ≤ -freePressureZero d μ by linarith) hψ0
        linarith
  unfold restBound
  rw [hvol, hW, hcard]
  linarith

/-- The state with all sites heavy shows `φ_h ≤ -μ_L`. -/
private theorem phiH_le_neg_reg {d L : ℕ} [NeZero L] (hL : 3 ≤ L) (U : Repulsion)
    (T : ℝ) (hT : 0 < T) (μ μL b : ℝ) (hb : 0 ≤ b) (s : ℕ) :
    phiH d L U T μ μL b s ≤ -μL := by
  classical
  have hN : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := volume_pos
  have h01 : IsOneParticleDM (0 : Matrix (Torus d L) (Torus d L) ℂ) :=
    ⟨Matrix.PosSemidef.zero, by rw [sub_zero]; exact Matrix.PosSemidef.one⟩
  let f : State d L U :=
    { heavyLaw := fun W => if W = Finset.univ then 1 else 0
      heavyLaw_nonneg := by
        intro W
        show (0 : ℝ) ≤ if W = Finset.univ then 1 else 0
        split_ifs <;> norm_num
      heavyLaw_sum := by
        show ∑ W : Finset (Torus d L), (if W = Finset.univ then (1 : ℝ) else 0) = 1
        rw [Finset.sum_ite_eq' Finset.univ (Finset.univ : Finset (Torus d L)) fun _ => (1 : ℝ),
          if_pos (Finset.mem_univ _)]
      dm := fun _ => 0
      dm_admissible := fun W => ⟨h01, fun _ x _ y => rfl⟩ }
  have hlaw : ∀ X : Finset (Torus d L) → ℝ,
      ∑ W : Finset (Torus d L), f.heavyLaw W * X W = X Finset.univ := by
    intro X
    have h : ∀ W ∈ (Finset.univ : Finset (Finset (Torus d L))), f.heavyLaw W * X W =
        if W = Finset.univ then X W else 0 := by
      intro W _
      show (if W = Finset.univ then (1 : ℝ) else 0) * X W = _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h, Finset.sum_ite_eq' Finset.univ Finset.univ X,
      if_pos (Finset.mem_univ _)]
  have hent0 : trBinEnt (0 : Matrix (Torus d L) (Torus d L) ℂ) = 0 := by
    unfold trBinEnt opBinEnt
    rw [cfc_apply_zero]
    have h : binEnt 0 = 0 := by
      unfold binEnt
      simp
    rw [h, map_zero, Matrix.trace_zero, Complex.zero_re]
  have hE : elecEnergy U μ (Finset.univ : Finset (Torus d L)) 0 = 0 := by
    rw [elecEnergy_eq_reg]
    simp
  have hF : freeEnergyFunc d L U T μ μL f = -μL * ((L ^ d : ℕ) : ℝ) := by
    rw [freeEnergyFunc_eq_sum, hlaw]
    have h1 : f.heavyLaw Finset.univ = 1 := if_pos rfl
    have h2 : f.dm Finset.univ = 0 := rfl
    rw [h1, h2, hE, hent0, card_torus, Real.log_one]
    ring
  have hg : heavyDensityFinite f = 1 := by
    unfold heavyDensityFinite
    rw [hlaw, card_torus]
    exact div_self hN.ne'
  have h1 := phiH_mul_le_restrictedFh hL U T hT μ μL b s f
  unfold restrictedFh at h1
  rw [hF, hg, max_eq_left (by linarith), mul_zero, add_zero] at h1
  exact le_of_mul_le_mul_right h1 hN

/-- The surface terms outside the two regions `φ` and `A`. -/
private noncomputable def restGain {d L : ℕ} [NeZero L] (c μ : ℝ)
    (φ ψ : Torus d L → ℝ) (A W : Finset (Torus d L))
    (Γ : Matrix (Torus d L) (Torus d L) ℂ) : ℝ :=
  c * bondGain ψ W + (1 / 2) * ∑ x ∈ W, ψ x ^ 2 * (Γ x x).re -
    (1 / 2) * ∑ x : Torus d L, (Γ x x).re * imsWeight φ (indR (heavyInterior A)) ψ x -
    |freePressureZero d μ| * ((((A \ heavyInterior A) \ W).card : ℕ) : ℝ)

/-- The free energy against the regional functionals and the surface terms: all bulk terms
    outside the regions are replaced by `φ_e` times the volume. -/
private theorem freeEnergy_ge_regional (d : ℕ) (hd : 2 ≤ d) (K : Set ℝ)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ))) :
    ∃ c C U₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < U₀ ∧
      ∀ μ ∈ K, ∀ U : Repulsion, U.ge U₀ → ∀ (L : ℕ) [NeZero L], 3 ≤ L →
        ∀ (T η b : ℝ) (s : ℕ), 0 < T → 0 < η → 0 ≤ b → ∀ (μL : ℝ),
          |μL - freePressureZero d μ| ≤ η →
          phiE d L U T μ μL b s = phiH d L U T μ μL b s →
          ∀ (f : State d L U) (φ ψ : Torus d L → ℝ) (A : Finset (Torus d L)),
            (∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) → (∀ x ∈ A, φ x = 0) →
            (∀ x, φ x ^ 2 + indR (heavyInterior A) x + ψ x ^ 2 = 1) →
            phiE d L U T μ μL b s *
                  (((L ^ d : ℕ) : ℝ) - ∑ x : Torus d L, φ x ^ 2 - (A.card : ℝ)) +
                (localFe d L U T μ μL φ f + localFh d L U T μ μL A f) +
                ∑ W : Finset (Torus d L), f.heavyLaw W * restGain c μ φ ψ A W (f.dm W) -
                (η + T * Real.log 2) *
                  (∑ x : Torus d L, ψ x ^ 2 + ((restSites φ A).card : ℝ)) -
                C * ((L ^ (d - 1) : ℕ) : ℝ) ≤
              freeEnergyFunc d L U T μ μL f := by
  obtain ⟨c, C, U₀, hc, hC, hU₀, H⟩ := freeEnergy_ge_regions d hd K hK_comp hK_sub
  refine ⟨c, C, U₀, hc, hC, hU₀, ?_⟩
  intro μ hμ U hU L _ hL T η b s hT hη hb μL hμL hcoex f φ ψ A hψ hφA hsum
  have h1 := H μ hμ U hU L hL T hT μL f φ ψ A hψ hsum
  have hΦ : phiE d L U T μ μL b s ≤ -μL := by
    rw [hcoex]
    exact phiH_le_neg_reg hL U T hT μ μL b hb s
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ, Φ = phiE d L U T μ μL b s := ⟨_, rfl⟩
  rw [← hΦdef] at hΦ ⊢
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = Φ * (((L ^ d : ℕ) : ℝ) - ∑ x : Torus d L, φ x ^ 2 -
      (A.card : ℝ)) - η * ∑ x : Torus d L, ψ x ^ 2 := ⟨_, rfl⟩
  have h2 : ∑ W : Finset (Torus d L), f.heavyLaw W * (V + restGain c μ φ ψ A W (f.dm W)) ≤
      ∑ W : Finset (Torus d L), f.heavyLaw W * restBound c μ μL φ ψ A W (f.dm W) := by
    refine Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left ?_ (f.heavyLaw_nonneg W)
    have h3 := restBound_ge c μ μL Φ η φ ψ A W (f.dm W) hη.le hφA hsum hΦ hμL
    rw [hV]
    unfold restGain
    linarith
  simp only [mul_add, Finset.sum_add_distrib] at h2
  rw [← Finset.sum_mul, f.heavyLaw_sum, one_mul, hV] at h2
  have h4 : 0 ≤ η * ((restSites φ A).card : ℝ) := mul_nonneg hη.le (Nat.cast_nonneg _)
  linarith

/-! ### Geometry of the shifted regions (Section 4.1) -/

private theorem zmodDist_cast_le {m : ℕ} [NeZero m] (a b : ℤ) (k : ℕ) (h1 : a - b ≤ (k : ℤ))
    (h2 : b - a ≤ (k : ℤ)) : zmodDist (a : ZMod m) (b : ZMod m) ≤ k := by
  have key : ∀ u v : ℤ, 0 ≤ u - v → u - v ≤ (k : ℤ) → ((u : ZMod m) - (v : ZMod m)).val ≤ k := by
    intro u v h0 hk
    have e : (u : ZMod m) - (v : ZMod m) = (((u - v).toNat : ℕ) : ZMod m) := by
      rw [← Int.cast_sub, ← Int.cast_natCast, Int.toNat_of_nonneg h0]
    rw [e, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)
  unfold zmodDist
  rcases le_total 0 (a - b) with h | h
  · exact (min_le_left _ _).trans (key a b h h1)
  · exact (min_le_right _ _).trans (key b a (by omega) h2)

private theorem exists_int_of_zmodDist {m : ℕ} [NeZero m] (x y : ZMod m) :
    ∃ e : ℤ, -(zmodDist x y : ℤ) ≤ e ∧ e ≤ (zmodDist x y : ℤ) ∧ y = x + (e : ZMod m) := by
  unfold zmodDist
  rcases le_total (x - y).val (y - x).val with h | h
  · rw [min_eq_left h]
    refine ⟨-((x - y).val : ℤ), le_refl _, by omega, ?_⟩
    rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring
  · rw [min_eq_right h]
    refine ⟨((y - x).val : ℤ), by omega, le_refl _, ?_⟩
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    ring

private theorem linf_exists {d L : ℕ} [NeZero L] {x y : Torus d L} {k : ℕ}
    (h : torusLinfDist x y ≤ k) :
    ∃ e : Fin d → ℤ, (∀ j, -(k : ℤ) ≤ e j ∧ e j ≤ (k : ℤ)) ∧ ∀ j, y j = x j + (e j : ZMod L) := by
  unfold torusLinfDist at h
  have h1 : ∀ j, zmodDist (x j) (y j) ≤ k := fun j =>
    (Finset.le_sup (f := fun j : Fin d => zmodDist (x j) (y j)) (Finset.mem_univ j)).trans h
  choose e he1 he2 he3 using fun j => exists_int_of_zmodDist (x j) (y j)
  refine ⟨e, fun j => ?_, he3⟩
  have a1 := h1 j
  have a2 := he1 j
  have a3 := he2 j
  constructor <;> omega

private theorem linf_le_of {d L : ℕ} [NeZero L] {x y : Torus d L} {k : ℕ} (e : Fin d → ℤ)
    (he : ∀ j, -(k : ℤ) ≤ e j ∧ e j ≤ (k : ℤ)) (h : ∀ j, y j = x j + (e j : ZMod L)) :
    torusLinfDist x y ≤ k := by
  unfold torusLinfDist
  refine Finset.sup_le fun j _ => ?_
  have h1 : x j = (((x j).val : ℤ) : ZMod L) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have h2 : y j = ((((x j).val : ℤ) + e j : ℤ) : ZMod L) := by
    rw [Int.cast_add, ← h1, h j]
  have h3 := zmodDist_cast_le (m := L) ((x j).val : ℤ) (((x j).val : ℤ) + e j) k
    (by have := (he j).1; omega) (by have := (he j).2; omega)
  rw [← h1, ← h2] at h3
  exact h3

private theorem linf_self {d L : ℕ} [NeZero L] (x : Torus d L) (k : ℕ) :
    torusLinfDist x x ≤ k :=
  linf_le_of (fun _ => 0) (fun j => ⟨by omega, by omega⟩) fun j => by simp

private theorem linf_symm {d L : ℕ} [NeZero L] {x y : Torus d L} {k : ℕ}
    (h : torusLinfDist x y ≤ k) : torusLinfDist y x ≤ k := by
  obtain ⟨e, he, hxy⟩ := linf_exists h
  refine linf_le_of (fun j => -e j) (fun j => ⟨by have := (he j).2; omega,
    by have := (he j).1; omega⟩) fun j => ?_
  rw [hxy j, Int.cast_neg]
  ring

private theorem linf_trans {d L : ℕ} [NeZero L] {x y z : Torus d L} {a b : ℕ}
    (h1 : torusLinfDist x y ≤ a) (h2 : torusLinfDist y z ≤ b) : torusLinfDist x z ≤ a + b := by
  obtain ⟨e, he, hxy⟩ := linf_exists h1
  obtain ⟨g, hg, hyz⟩ := linf_exists h2
  refine linf_le_of (fun j => e j + g j) (fun j => ?_) fun j => ?_
  · have := he j
    have := hg j
    constructor <;> push_cast <;> omega
  · rw [hyz j, hxy j, Int.cast_add]
    ring

private theorem linf_split {d L : ℕ} [NeZero L] {x z : Torus d L} {k : ℕ}
    (h : torusLinfDist x z ≤ k + 1) :
    ∃ y : Torus d L, torusLinfDist x y ≤ k ∧ torusLinfDist y z ≤ 1 := by
  obtain ⟨e, he, hxz⟩ := linf_exists h
  let g : Fin d → ℤ := fun j => if 0 < e j then 1 else if e j < 0 then -1 else 0
  have hg : ∀ j, (0 < e j ∧ g j = 1) ∨ (e j < 0 ∧ g j = -1) ∨ (e j = 0 ∧ g j = 0) := by
    intro j
    show (0 < e j ∧ (if 0 < e j then (1 : ℤ) else if e j < 0 then -1 else 0) = 1) ∨
      (e j < 0 ∧ (if 0 < e j then (1 : ℤ) else if e j < 0 then -1 else 0) = -1) ∨
      (e j = 0 ∧ (if 0 < e j then (1 : ℤ) else if e j < 0 then -1 else 0) = 0)
    split_ifs <;> omega
  refine ⟨fun j => x j + ((e j - g j : ℤ) : ZMod L), linf_le_of (fun j => e j - g j)
    (fun j => ?_) (fun j => rfl), linf_le_of g (fun j => ?_) fun j => ?_⟩
  · have h1 := he j
    push_cast at h1
    have h2 := hg j
    constructor <;> omega
  · have h2 := hg j
    constructor <;> omega
  · show z j = x j + ((e j - g j : ℤ) : ZMod L) + (g j : ZMod L)
    rw [hxz j, Int.cast_sub]
    ring

private theorem linf_of_torusAdj {d L : ℕ} [NeZero L] {x y : Torus d L} (h : torusAdj x y) :
    torusLinfDist x y ≤ 1 := by
  classical
  obtain ⟨i, h1, h2⟩ := h
  rcases h2 with h2 | h2
  · refine linf_le_of (fun j => if j = i then 1 else 0) (fun j => ?_) fun j => ?_
    · show -((1 : ℕ) : ℤ) ≤ (if j = i then (1 : ℤ) else 0) ∧ (if j = i then (1 : ℤ) else 0) ≤ _
      split_ifs <;> simp
    · by_cases hj : j = i
      · subst hj
        simp [h2]
      · simp [hj, h1 j hj]
  · refine linf_le_of (fun j => if j = i then -1 else 0) (fun j => ?_) fun j => ?_
    · show -((1 : ℕ) : ℤ) ≤ (if j = i then (-1 : ℤ) else 0) ∧ (if j = i then (-1 : ℤ) else 0) ≤ _
      split_ifs <;> simp
    · by_cases hj : j = i
      · subst hj
        simp [h2]
      · simp [hj, h1 j hj]

/-- The cube that contains the site `x`. -/
private def gridCube {d L : ℕ} (t : ℕ) (x : Torus d L) : Torus d (L / t) :=
  fun j => (((x j).val / t : ℕ) : ZMod (L / t))

private theorem mem_cubeSites_iff_reg {d L t : ℕ} [NeZero L] [NeZero (L / t)] (ht : t ∣ L)
    (x : Torus d L) (q : Torus d (L / t)) : x ∈ cubeSites L t q ↔ gridCube t x = q := by
  have hlt : ∀ a : ZMod L, a.val / t < L / t := by
    intro a
    refine Nat.div_lt_of_lt_mul ?_
    rw [Nat.mul_div_cancel' ht]
    exact ZMod.val_lt a
  unfold cubeSites
  rw [Finset.mem_filter]
  constructor
  · intro h
    funext j
    show (((x j).val / t : ℕ) : ZMod (L / t)) = q j
    rw [h.2 j]
    exact ZMod.natCast_zmod_val (q j)
  · intro h
    refine ⟨Finset.mem_univ _, fun j => ?_⟩
    have hj : (((x j).val / t : ℕ) : ZMod (L / t)) = q j := congrFun h j
    rw [← hj, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt (x j))]

private theorem gridCube_int {d L t : ℕ} [NeZero L] (ht : t ∣ L) (ht0 : 0 < t) (x : Torus d L)
    (j : Fin d) (v : ℤ) (h : x j = (v : ZMod L)) :
    gridCube t x j = ((v / (t : ℤ) : ℤ) : ZMod (L / t)) := by
  show (((x j).val / t : ℕ) : ZMod (L / t)) = _
  obtain ⟨m, hm⟩ := ht
  have hLt : L / t = m := by rw [hm]; exact Nat.mul_div_cancel_left _ ht0
  have ht1 : (t : ℤ) ≠ 0 := by omega
  have h1 : ((x j).val : ℤ) = v % (L : ℤ) := by rw [h]; exact ZMod.val_intCast v
  have h2 : (((x j).val / t : ℕ) : ℤ) = v / (t : ℤ) + (-((m : ℤ) * (v / (L : ℤ)))) := by
    rw [Int.natCast_div, h1]
    have h3 : v % (L : ℤ) = v + (t : ℤ) * (-((m : ℤ) * (v / (L : ℤ)))) := by
      have h4 := Int.emod_def v (L : ℤ)
      have h5 : (L : ℤ) = (t : ℤ) * (m : ℤ) := by exact_mod_cast hm
      rw [h4]
      generalize v / (L : ℤ) = u
      rw [h5]
      ring
    rw [h3, Int.add_mul_ediv_left _ _ ht1]
  rw [← Int.cast_natCast (R := ZMod (L / t)), h2, Int.cast_add, Int.cast_neg, Int.cast_mul,
    Int.cast_natCast, ← hLt, ZMod.natCast_self]
  ring

/-- Cubes of two sites with a displacement of at most `2 t`. -/
private theorem gridCube_near {d L t : ℕ} [NeZero L] [NeZero (L / t)] (ht : t ∣ L) (ht0 : 0 < t)
    (x y : Torus d L) (e : Fin d → ℤ) (he : ∀ j, -(2 * (t : ℤ)) ≤ e j ∧ e j ≤ 2 * (t : ℤ))
    (h : ∀ j, y j = x j + (e j : ZMod L)) :
    torusLinfDist (gridCube t x) (gridCube t y) ≤ 2 := by
  have ht1 : (0 : ℤ) < (t : ℤ) := by omega
  have hx : ∀ j, x j = (((x j).val : ℤ) : ZMod L) := fun j => by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hy : ∀ j, y j = ((((x j).val : ℤ) + e j : ℤ) : ZMod L) := fun j => by
    rw [Int.cast_add, ← hx j, h j]
  refine linf_le_of (fun j => (((x j).val : ℤ) + e j) / (t : ℤ) - ((x j).val : ℤ) / (t : ℤ))
    (fun j => ?_) fun j => ?_
  · have a1 : ((x j).val : ℤ) + (-2) * (t : ℤ) ≤ ((x j).val : ℤ) + e j := by
      have := (he j).1; omega
    have a2 : ((x j).val : ℤ) + e j ≤ ((x j).val : ℤ) + 2 * (t : ℤ) := by
      have := (he j).2; omega
    have b1 := Int.ediv_le_ediv ht1 a1
    have b2 := Int.ediv_le_ediv ht1 a2
    rw [Int.add_mul_ediv_right _ _ ht1.ne'] at b1 b2
    constructor <;> push_cast <;> omega
  · rw [gridCube_int ht ht0 x j _ (hx j), gridCube_int ht ht0 y j _ (hy j), ← Int.cast_add]
    congr 1
    ring

private theorem mem_unionCubes_iff {d L t : ℕ} [NeZero L] [NeZero (L / t)] (ht : t ∣ L)
    (O : Finset (Torus d (L / t))) (x : Torus d L) :
    x ∈ unionCubes L t O ↔ gridCube t x ∈ O := by
  unfold unionCubes
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨q, hq, hx⟩
    rw [(mem_cubeSites_iff_reg ht x q).mp hx]
    exact hq
  · intro h
    exact ⟨_, h, (mem_cubeSites_iff_reg ht x _).mpr rfl⟩

private theorem mem_shift_iff {d L : ℕ} (O : Finset (Torus d L)) (τ x : Torus d L) :
    x ∈ O.image (· + τ) ↔ x - τ ∈ O := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have h : x - τ = y := by rw [← hyx]; exact add_sub_cancel_right y τ
    rw [h]
    exact hy
  · intro h
    exact ⟨x - τ, h, sub_add_cancel x τ⟩

private theorem distToComp_le_iff {d L : ℕ} [NeZero L] {A : Finset (Torus d L)}
    (hA : A ≠ Finset.univ) (x : Torus d L) (k : ℕ) :
    distToComp A x ≤ k ↔ ∃ y, y ∉ A ∧ torusLinfDist x y ≤ k := by
  have hne : (Finset.univ \ A).Nonempty := by
    by_contra h
    refine hA (Finset.eq_univ_iff_forall.mpr fun x => ?_)
    by_contra hx
    exact h ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩
  unfold distToComp
  rw [dif_pos hne]
  constructor
  · intro h
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image
      (fun y => torusLinfDist x y)))
    exact ⟨y, (Finset.mem_sdiff.mp hy).2, by rw [hxy]; exact h⟩
  · rintro ⟨y, hy, hxy⟩
    exact (Finset.min'_le _ _ (Finset.mem_image.mpr
      ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩)).trans hxy

private theorem distToComp_step {d L : ℕ} [NeZero L] {A : Finset (Torus d L)}
    (hA : A ≠ Finset.univ) {x y : Torus d L} (h : torusAdj x y) :
    distToComp A x ≤ distToComp A y + 1 := by
  obtain ⟨z, hz, hyz⟩ := (distToComp_le_iff hA y _).mp (le_refl _)
  rw [distToComp_le_iff hA]
  refine ⟨z, hz, ?_⟩
  rw [Nat.add_comm]
  exact linf_trans (linf_of_torusAdj h) hyz

private theorem distToComp_pos_iff {d L : ℕ} [NeZero L] {A : Finset (Torus d L)}
    (hA : A ≠ Finset.univ) (x : Torus d L) : 1 ≤ distToComp A x ↔ x ∈ A := by
  constructor
  · intro h
    by_contra hx
    have := (distToComp_le_iff hA x 0).mpr ⟨x, hx, linf_self x 0⟩
    omega
  · intro h
    by_contra h0
    obtain ⟨y, hy, hxy⟩ := (distToComp_le_iff hA x 0).mp (by omega)
    obtain ⟨e, he, hxe⟩ := linf_exists hxy
    refine hy ?_
    have : y = x := by
      funext j
      have h1 := he j
      have h2 : e j = 0 := by omega
      rw [hxe j, h2, Int.cast_zero, add_zero]
    rw [this]
    exact h

/-- Every shift has the form `n` with `0 ≤ n j < s`. -/
private theorem mem_shiftVectors_iff {d L s : ℕ} (τ : Torus d L) :
    τ ∈ shiftVectors d L s ↔ ∃ v : Fin d → Fin s, (fun j => ((v j).val : ZMod L)) = τ := by
  unfold shiftVectors
  rw [Finset.mem_image]
  exact ⟨fun ⟨v, _, h⟩ => ⟨v, h⟩, fun ⟨v, h⟩ => ⟨v, Finset.mem_univ _, h⟩⟩

private theorem card_shiftVectors {d L s : ℕ} [NeZero L] (hs : s ≤ L) :
    (shiftVectors d L s).card = s ^ d := by
  unfold shiftVectors
  rw [Finset.card_image_of_injective]
  · simp
  · intro v v' h
    funext j
    have h1 : (((v j).val : ℕ) : ZMod L) = (((v' j).val : ℕ) : ZMod L) := congrFun h j
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
    exact Fin.ext (h2.eq_of_lt_of_lt (lt_of_lt_of_le (v j).isLt hs)
      (lt_of_lt_of_le (v' j).isLt hs))

/-- A shift moves a site by at most two cubes, also after a further step of length `R ≤ s`. -/
private theorem gridCube_shift_near {d L s R : ℕ} [NeZero L] [NeZero (L / s)] (hs : s ∣ L)
    (hs0 : 0 < s) (hR : R ≤ s) {x y τ : Torus d L} (hτ : τ ∈ shiftVectors d L s)
    (hxy : torusLinfDist x y ≤ R) :
    torusLinfDist (gridCube s x) (gridCube s (y - τ)) ≤ 2 := by
  obtain ⟨v, rfl⟩ := (mem_shiftVectors_iff τ).mp hτ
  obtain ⟨e, he, hy⟩ := linf_exists hxy
  refine gridCube_near hs hs0 x _ (fun j => e j - ((v j).val : ℤ)) (fun j => ?_) fun j => ?_
  · have h1 := he j
    have h2 := (v j).isLt
    constructor <;> omega
  · show y j - (((v j).val : ℕ) : ZMod L) = _
    rw [hy j, Int.cast_sub, Int.cast_natCast]
    ring

/-- The layer of depth `R` inside a region `A`. -/
private def inLayer {d L : ℕ} [NeZero L] (A : Finset (Torus d L)) (R : ℕ) (x : Torus d L) :
    Prop :=
  A ≠ Finset.univ ∧ 1 ≤ distToComp A x ∧ distToComp A x ≤ R

private instance {d L : ℕ} [NeZero L] (A : Finset (Torus d L)) (R : ℕ) (x : Torus d L) :
    Decidable (inLayer A R x) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The shifts `n < s` that put the residue of `v - n` next to a multiple of `s`. -/
private def badShift (s R : ℕ) (v : ℤ) : Finset (Fin s) :=
  Finset.univ.filter fun n : Fin s =>
    (v - (n.val : ℤ)) % (s : ℤ) < (R : ℤ) ∨ (s : ℤ) - (R : ℤ) ≤ (v - (n.val : ℤ)) % (s : ℤ)

private theorem card_badShift_le {s R : ℕ} (hs0 : 0 < s) (v : ℤ) :
    (badShift s R v).card ≤ 2 * R := by
  classical
  have hs1 : (0 : ℤ) < (s : ℤ) := by omega
  have h1 : (badShift s R v).card ≤
      (Finset.range R ∪ (Finset.range R).image fun i => s - R + i).card := by
    refine Finset.card_le_card_of_injOn (fun n => ((v - (n.val : ℤ)) % (s : ℤ)).toNat) ?_ ?_
    · intro n hn
      have hn1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
      have a1 := Int.emod_nonneg (v - (n.val : ℤ)) hs1.ne'
      have a2 := Int.emod_lt_of_pos (v - (n.val : ℤ)) hs1
      refine Finset.mem_coe.mpr (Finset.mem_union.mpr ?_)
      rcases hn1 with hn1 | hn1
      · left
        refine Finset.mem_range.mpr ?_
        show ((v - (n.val : ℤ)) % (s : ℤ)).toNat < R
        omega
      · right
        refine Finset.mem_image.mpr
          ⟨((v - (n.val : ℤ)) % (s : ℤ)).toNat - (s - R), Finset.mem_range.mpr ?_, ?_⟩
        · omega
        · show s - R + (((v - (n.val : ℤ)) % (s : ℤ)).toNat - (s - R)) =
            ((v - (n.val : ℤ)) % (s : ℤ)).toNat
          omega
    · intro n _ n' _ h
      have a1 := Int.emod_nonneg (v - (n.val : ℤ)) hs1.ne'
      have a2 := Int.emod_nonneg (v - (n'.val : ℤ)) hs1.ne'
      have h' : ((v - (n.val : ℤ)) % (s : ℤ)).toNat = ((v - (n'.val : ℤ)) % (s : ℤ)).toNat := h
      have h2 : (v - (n.val : ℤ)) % (s : ℤ) = (v - (n'.val : ℤ)) % (s : ℤ) := by omega
      have h4 : (s : ℤ) ∣ (v - (n.val : ℤ)) - (v - (n'.val : ℤ)) :=
        Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h2)
      obtain ⟨c, hc⟩ := h4
      have b1 := n.isLt
      have b2 := n'.isLt
      have hc0 : c = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h5 | h5
        · have : (s : ℤ) * c ≤ (s : ℤ) * (-1) := mul_le_mul_of_nonneg_left (by omega) hs1.le
          omega
        · have : (s : ℤ) * 1 ≤ (s : ℤ) * c := mul_le_mul_of_nonneg_left (by omega) hs1.le
          omega
      rw [hc0, mul_zero] at hc
      exact Fin.ext (by omega)
  refine h1.trans ((Finset.card_union_le _ _).trans ?_)
  have h2 : ((Finset.range R).image fun i => s - R + i).card ≤ (Finset.range R).card :=
    Finset.card_image_le
  rw [Finset.card_range] at h2 ⊢
  omega

/-- If a step of length `R` leaves the shifted region, some coordinate of the shift is bad. -/
private theorem exists_badShift {d L s R : ℕ} [NeZero L] [NeZero (L / s)] (hs : s ∣ L)
    (hs0 : 0 < s) (O : Finset (Torus d (L / s))) (v : Fin d → Fin s)
    {x y : Torus d L} (hxy : torusLinfDist x y ≤ R)
    (hx : x - (fun j => ((v j).val : ZMod L)) ∈ unionCubes L s O)
    (hy : y - (fun j => ((v j).val : ZMod L)) ∉ unionCubes L s O) :
    ∃ j, v j ∈ badShift s R ((x j).val : ℤ) := by
  by_contra hcon
  have hs1 : (0 : ℤ) < (s : ℤ) := by omega
  obtain ⟨e, he, hye⟩ := linf_exists hxy
  rw [mem_unionCubes_iff hs] at hx hy
  refine hy ?_
  have h0 : ∀ j, x j = (((x j).val : ℤ) : ZMod L) := fun j => by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have heq : gridCube s (y - fun j => ((v j).val : ZMod L)) =
      gridCube s (x - fun j => ((v j).val : ZMod L)) := by
    funext j
    have e1 : (x - fun j => ((v j).val : ZMod L)) j =
        ((((x j).val : ℤ) - ((v j).val : ℤ) : ℤ) : ZMod L) := by
      rw [Int.cast_sub, ← h0 j, Int.cast_natCast]
      rfl
    have e2 : (y - fun j => ((v j).val : ZMod L)) j =
        ((((x j).val : ℤ) - ((v j).val : ℤ) + e j : ℤ) : ZMod L) := by
      rw [Int.cast_add, Int.cast_sub, ← h0 j, Int.cast_natCast]
      show y j - _ = _
      rw [hye j]
      ring
    rw [gridCube_int hs hs0 _ j _ e1, gridCube_int hs hs0 _ j _ e2]
    congr 1
    have hj : v j ∉ badShift s R ((x j).val : ℤ) := fun h => hcon ⟨j, h⟩
    have hj1 : ¬ ((((x j).val : ℤ) - ((v j).val : ℤ)) % (s : ℤ) < (R : ℤ) ∨
        (s : ℤ) - (R : ℤ) ≤ (((x j).val : ℤ) - ((v j).val : ℤ)) % (s : ℤ)) := fun h =>
      hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have he1 := he j
    generalize ((x j).val : ℤ) - ((v j).val : ℤ) = u at hj1 ⊢
    have h1 := Int.emod_add_mul_ediv u (s : ℤ)
    have h2 : u + e j = (u % (s : ℤ) + e j) + (s : ℤ) * (u / (s : ℤ)) := by omega
    rw [h2, Int.add_mul_ediv_left _ _ hs1.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega),
      zero_add]
  rw [heq]
  exact hx

private theorem card_pi_bad {d s : ℕ} (hd : 1 ≤ d) (B : Finset (Fin s)) (j : Fin d) :
    ((Finset.univ : Finset (Fin d → Fin s)).filter fun v => v j ∈ B).card =
      B.card * s ^ (d - 1) := by
  classical
  have h1 : ((Finset.univ : Finset (Fin d → Fin s)).filter fun v => v j ∈ B) =
      Fintype.piFinset (fun i => if i = j then B else Finset.univ) := by
    ext v
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i = j
      · rw [if_pos hi, hi]
        exact h.2
      · rw [if_neg hi]
        exact Finset.mem_univ _
    · intro h
      have h2 := h j
      rw [if_pos rfl] at h2
      exact ⟨Finset.mem_univ _, h2⟩
  rw [h1, Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), if_pos rfl]
  congr 1
  have h3 : ∀ i ∈ Finset.univ.erase j,
      (if i = j then B else (Finset.univ : Finset (Fin s))).card = s := by
    intro i hi
    rw [if_neg (Finset.ne_of_mem_erase hi), Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_congr rfl h3, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

/-- A fixed site lies in the layer of depth `R` for few shifts. -/
private theorem card_layer_shifts {d L s R : ℕ} [NeZero L] [NeZero (L / s)] (hd : 1 ≤ d)
    (hs : s ∣ L) (hs0 : 0 < s) (O : Finset (Torus d (L / s))) (x : Torus d L) :
    ((shiftVectors d L s).filter fun τ =>
      inLayer ((unionCubes L s O).image (· + τ)) R x).card ≤ d * (2 * R * s ^ (d - 1)) := by
  classical
  have h1 : ((shiftVectors d L s).filter fun τ =>
      inLayer ((unionCubes L s O).image (· + τ)) R x) ⊆
      ((Finset.univ : Finset (Fin d)).biUnion fun j =>
        (Finset.univ : Finset (Fin d → Fin s)).filter fun v =>
          v j ∈ badShift s R ((x j).val : ℤ)).image
        (fun v j => ((v j).val : ZMod L)) := by
    intro τ hτ
    obtain ⟨hτ1, hne, hlo, hhi⟩ := Finset.mem_filter.mp hτ
    obtain ⟨v, hv⟩ := (mem_shiftVectors_iff τ).mp hτ1
    have hx := (distToComp_pos_iff hne x).mp hlo
    obtain ⟨y, hy, hxy⟩ := (distToComp_le_iff hne x R).mp hhi
    rw [mem_shift_iff] at hx hy
    rw [← hv] at hx hy
    obtain ⟨j, hj⟩ := exists_badShift hs hs0 O v hxy hx hy
    exact Finset.mem_image.mpr ⟨v, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩, hv⟩
  refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans
    (Finset.card_biUnion_le.trans ?_))
  calc ∑ j : Fin d, ((Finset.univ : Finset (Fin d → Fin s)).filter fun v =>
          v j ∈ badShift s R ((x j).val : ℤ)).card
      ≤ ∑ _j : Fin d, 2 * R * s ^ (d - 1) := Finset.sum_le_sum fun j _ => by
        rw [card_pi_bad hd]
        exact Nat.mul_le_mul_right _ (card_badShift_le hs0 _)
    _ = d * (2 * R * s ^ (d - 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Sites of the layer lie in boundary cubes. -/
private theorem boundary_of_layer {d L s R : ℕ} [NeZero L] [NeZero (L / s)]
    (hs : s ∣ L) (hs0 : 0 < s) (hR : R ≤ s) (O : Finset (Torus d (L / s))) {x τ : Torus d L}
    (hτ : τ ∈ shiftVectors d L s)
    (h : inLayer ((unionCubes L s O).image (· + τ)) R x) : gridCube s x ∈ boundaryCubes O := by
  obtain ⟨hne, hlo, hhi⟩ := h
  have hx := (distToComp_pos_iff hne x).mp hlo
  obtain ⟨y, hy, hxy⟩ := (distToComp_le_iff hne x R).mp hhi
  rw [mem_shift_iff, mem_unionCubes_iff hs] at hx hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ⟨_, hx, gridCube_shift_near hs hs0 (Nat.zero_le s) hτ (linf_self x 0)⟩,
    ⟨_, hy, gridCube_shift_near hs hs0 hR hτ hxy⟩⟩

/-- The mean of the layer indicator over the shifts. -/
private theorem sum_layer_le {d L s R : ℕ} [NeZero L] [NeZero (L / s)] (hd : 1 ≤ d)
    (hs : s ∣ L) (hs0 : 0 < s) (hR : R ≤ s) (O : Finset (Torus d (L / s))) (x : Torus d L) :
    ∑ τ ∈ shiftVectors d L s,
        (if inLayer ((unionCubes L s O).image (· + τ)) R x then (1 : ℝ) else 0) ≤
      ((d * (2 * R * s ^ (d - 1)) : ℕ) : ℝ) *
        (if gridCube s x ∈ boundaryCubes O then 1 else 0) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases hx : gridCube s x ∈ boundaryCubes O
  · rw [if_pos hx, mul_one]
    exact Nat.cast_le.mpr (card_layer_shifts hd hs hs0 O x)
  · rw [if_neg hx, mul_zero, Finset.filter_eq_empty_iff.mpr fun τ hτ h =>
      hx (boundary_of_layer hs hs0 hR O hτ h)]
    simp

/-! ### Cube kinds away from the contour -/

private theorem contourDist_le_iff {d m : ℕ} [NeZero m] (kind : Torus d m → BlockLabel)
    (q : Torus d m) (r : ℕ) :
    contourDist kind q ≤ (r : WithTop ℕ) ↔ ∃ c ∈ contourCubes kind, torusLinfDist q c ≤ r := by
  unfold contourDist
  dsimp only
  by_cases hne : (contourCubes kind).Nonempty
  · rw [dif_pos hne]
    constructor
    · intro h
      obtain ⟨c, hc, hqc⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image
        (fun q' => torusLinfDist q q')))
      exact ⟨c, hc, by rw [hqc]; exact WithTop.coe_le_coe.mp h⟩
    · rintro ⟨c, hc, h⟩
      exact WithTop.coe_le_coe.mpr
        ((Finset.min'_le _ _ (Finset.mem_image_of_mem _ hc)).trans h)
  · rw [dif_neg hne]
    constructor
    · intro h
      exact absurd (top_le_iff.mp h) (WithTop.coe_ne_top)
    · rintro ⟨c, hc, _⟩
      exact absurd ⟨c, hc⟩ hne

private theorem contourDist_near {d m : ℕ} [NeZero m] (kind : Torus d m → BlockLabel)
    {q q' : Torus d m} {r k : ℕ} (h : torusLinfDist q q' ≤ k)
    (hq : contourDist kind q' ≤ (r : WithTop ℕ)) :
    contourDist kind q ≤ ((k + r : ℕ) : WithTop ℕ) := by
  obtain ⟨c, hc, hqc⟩ := (contourDist_le_iff kind q' r).mp hq
  exact (contourDist_le_iff kind q _).mpr ⟨c, hc, linf_trans h hqc⟩

private theorem kind_step {d m : ℕ} [NeZero m] (kind : Torus d m → BlockLabel)
    {q q' : Torus d m} (h : torusLinfDist q q' ≤ 1)
    (hq : ¬ contourDist kind q ≤ ((1 : ℕ) : WithTop ℕ)) : kind q' = kind q := by
  have h1 : q ∉ contourCubes kind := fun hc =>
    hq ((contourDist_le_iff kind q 1).mpr ⟨q, hc, linf_self q 1⟩)
  have h2 : q' ∉ contourCubes kind := fun hc =>
    hq ((contourDist_le_iff kind q 1).mpr ⟨q', hc, h⟩)
  by_contra hne
  have hqq : q ≠ q' := fun e => hne (by rw [e])
  obtain ⟨e, he, hqe⟩ := linf_exists h
  have hnb : gridNeighbor q q' := by
    refine ⟨hqq, fun j => ?_⟩
    have h3 := he j
    have h4 : e j = 0 ∨ e j = 1 ∨ e j = -1 := by push_cast at h3; omega
    have h5 := hqe j
    rcases h4 with h4 | h4 | h4 <;> rw [h4] at h5
    · left; simpa using h5
    · right; left; simpa using h5
    · right; right; rw [h5]; simp
  have k1 : kind q ≠ .n := fun hk =>
    h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hk⟩)
  have k2 : kind q' ≠ .n := fun hk =>
    h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hk⟩)
  cases hk : kind q <;> cases hk' : kind q'
  · exact hne (by rw [hk, hk'])
  · exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨hk, q', hnb, hk'⟩)⟩)
  · exact k2 hk'
  · exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr ⟨hk, q', hnb, hk'⟩)⟩)
  · exact hne (by rw [hk, hk'])
  · exact k2 hk'
  · exact k1 hk
  · exact k1 hk
  · exact k1 hk

private theorem kind_const {d m : ℕ} [NeZero m] (kind : Torus d m → BlockLabel) (k : ℕ) :
    ∀ {q q' : Torus d m}, torusLinfDist q q' ≤ k →
      ¬ contourDist kind q ≤ (k : WithTop ℕ) → kind q' = kind q := by
  induction k with
  | zero =>
      intro q q' h _
      obtain ⟨e, he, hqe⟩ := linf_exists h
      have h1 : q' = q := by
        funext j
        have h2 := he j
        have h3 : e j = 0 := by omega
        rw [hqe j, h3, Int.cast_zero, add_zero]
      rw [h1]
  | succ k ih =>
      intro q q' h hq
      obtain ⟨p, h1, h2⟩ := linf_split h
      have h3 : ¬ contourDist kind q ≤ (k : WithTop ℕ) := fun hc =>
        hq (hc.trans (WithTop.coe_le_coe.mpr (Nat.le_succ k)))
      rw [← ih h1 h3]
      exact kind_step kind h2 fun hc => hq (contourDist_near kind h1 hc)

/-- The cubes of kind `ℓ` at distance more than `r` from the contour. -/
private noncomputable def farCubes {d m : ℕ} [NeZero m] (kind : Torus d m → BlockLabel)
    (ℓ : BlockLabel) (r : ℕ) : Finset (Torus d m) :=
  Finset.univ.filter fun q => kind q = ℓ ∧ ¬ contourDist kind q ≤ (r : WithTop ℕ)

private theorem mem_farCubes {d m : ℕ} [NeZero m] (kind : Torus d m → BlockLabel)
    (ℓ : BlockLabel) (r : ℕ) (q : Torus d m) :
    q ∈ farCubes kind ℓ r ↔ kind q = ℓ ∧ ¬ contourDist kind q ≤ (r : WithTop ℕ) := by
  unfold farCubes
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

private theorem not_contourDist_mono {d m : ℕ} [NeZero m] {kind : Torus d m → BlockLabel}
    {q : Torus d m} {a b : ℕ} (hab : a ≤ b) (h : ¬ contourDist kind q ≤ (b : WithTop ℕ)) :
    ¬ contourDist kind q ≤ (a : WithTop ℕ) := fun hc =>
  h (hc.trans (WithTop.coe_le_coe.mpr hab))

private theorem boundary_far {d m : ℕ} [NeZero m] {kind : Torus d m → BlockLabel}
    {ℓ : BlockLabel} {r : ℕ} (hr : 4 ≤ r) {q : Torus d m}
    (hq : q ∈ boundaryCubes (farCubes kind ℓ r)) :
    kind q = ℓ ∧ contourDist kind q ≤ ((r + 2 : ℕ) : WithTop ℕ) := by
  obtain ⟨-, ⟨q₁, h1, h1q⟩, q₂, h2, h2q⟩ := Finset.mem_filter.mp hq
  obtain ⟨hk1, hd1⟩ := (mem_farCubes kind ℓ r q₁).mp h1
  have hq1 : torusLinfDist q₁ q ≤ 2 := linf_symm h1q
  have hk : kind q = ℓ := by
    rw [← hk1]
    exact kind_const kind 2 hq1 (not_contourDist_mono (by omega) hd1)
  refine ⟨hk, ?_⟩
  have hk2 : kind q₂ = ℓ := by
    rw [← hk1]
    exact kind_const kind 4 (linf_trans hq1 h2q) (not_contourDist_mono hr hd1)
  have hd2 : contourDist kind q₂ ≤ (r : WithTop ℕ) := by
    by_contra hc
    exact h2 ((mem_farCubes kind ℓ r q₂).mpr ⟨hk2, hc⟩)
  rw [Nat.add_comm]
  exact contourDist_near kind h2q hd2

/-- The cubes whose neighbours at distance `≤ 2` all lie in `O`. -/
private noncomputable def innerCubes {d m : ℕ} [NeZero m] (O : Finset (Torus d m)) :
    Finset (Torus d m) :=
  Finset.univ.filter fun q => ∀ q', torusLinfDist q q' ≤ 2 → q' ∈ O

private theorem inner_or_boundary {d m : ℕ} [NeZero m] (O : Finset (Torus d m))
    {q q' : Torus d m} (h : torusLinfDist q q' ≤ 2) (hq' : q' ∈ O) :
    q ∈ innerCubes O ∨ q ∈ boundaryCubes O := by
  by_cases hq : ∀ p, torusLinfDist q p ≤ 2 → p ∈ O
  · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
  · rw [not_forall] at hq
    obtain ⟨p, hp⟩ := hq
    rw [Classical.not_imp] at hp
    exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨q', hq', h⟩, p, hp.2, hp.1⟩)

/-- Over an inner cube the shifted region is deep. -/
private theorem deep_of_inner {d L s R : ℕ} [NeZero L] [NeZero (L / s)] (hs : s ∣ L)
    (hs0 : 0 < s) (hR : R ≤ s) (O : Finset (Torus d (L / s))) {x τ : Torus d L}
    (hτ : τ ∈ shiftVectors d L s) (hx : gridCube s x ∈ innerCubes O)
    (hne : (unionCubes L s O).image (· + τ) ≠ Finset.univ) :
    R < distToComp ((unionCubes L s O).image (· + τ)) x := by
  by_contra hcon
  obtain ⟨y, hy, hxy⟩ := (distToComp_le_iff hne x R).mp (not_lt.mp hcon)
  rw [mem_shift_iff, mem_unionCubes_iff hs] at hy
  exact hy ((Finset.mem_filter.mp hx).2 _ (gridCube_shift_near hs hs0 hR hτ hxy))

/-! ### The cutoffs and the surface terms -/

/-- The angle whose sine is the cutoff `gasPhi`. -/
private noncomputable def gasAngle {d L : ℕ} [NeZero L] (A : Finset (Torus d L)) (w : ℕ)
    (x : Torus d L) : ℝ :=
  if A = Finset.univ then Real.pi / 2
  else (Real.pi / 2) * clamp01 ((distToComp A x : ℝ) / (w : ℝ) - 1)

private theorem gasPhi_eq_sin {d L : ℕ} [NeZero L] (O : Finset (Torus d L)) (w : ℕ)
    (τ x : Torus d L) : gasPhi O w τ x = Real.sin (gasAngle (O.image (· + τ)) w x) := by
  unfold gasPhi gasAngle
  dsimp only
  by_cases h : O.image (· + τ) = Finset.univ
  · rw [if_pos h, if_pos h, Real.sin_pi_div_two]
  · rw [if_neg h, if_neg h]

private theorem clamp01_mem (u : ℝ) : 0 ≤ clamp01 u ∧ clamp01 u ≤ 1 := by
  unfold clamp01
  exact ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

private theorem clamp01_sub_le {u v δ : ℝ} (hδ : 0 ≤ δ) (h : u ≤ v + δ) :
    clamp01 u ≤ clamp01 v + δ := by
  unfold clamp01
  rcases le_total (max v 0) 1 with h1 | h1
  · rw [min_eq_left h1]
    refine (min_le_left _ _).trans (max_le ?_ ?_)
    · have := le_max_left v 0
      linarith
    · have := le_max_right v 0
      linarith
  · rw [min_eq_right h1]
    refine (min_le_right _ _).trans ?_
    linarith

private theorem gasAngle_mem {d L : ℕ} [NeZero L] (A : Finset (Torus d L)) (w : ℕ)
    (x : Torus d L) : 0 ≤ gasAngle A w x ∧ gasAngle A w x ≤ Real.pi / 2 := by
  have hpi := Real.pi_pos
  unfold gasAngle
  split_ifs with h
  · exact ⟨by linarith, le_refl _⟩
  · have h1 := clamp01_mem ((distToComp A x : ℝ) / (w : ℝ) - 1)
    exact ⟨mul_nonneg (by linarith) h1.1, mul_le_of_le_one_right (by linarith) h1.2⟩

/-- Outside the layer of depth `2 w` the angle is `0` or `π / 2`. -/
private theorem gasAngle_of_not_layer {d L w : ℕ} [NeZero L] (hw : 1 ≤ w)
    (A : Finset (Torus d L)) (x : Torus d L) (h : ¬ inLayer A (2 * w) x) :
    (gasAngle A w x = 0 ∧ x ∉ A) ∨ gasAngle A w x = Real.pi / 2 := by
  have hw0 : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  by_cases hA : A = Finset.univ
  · right
    unfold gasAngle
    rw [if_pos hA]
  · by_cases h1 : 1 ≤ distToComp A x
    · right
      have h2 : 2 * w < distToComp A x := by
        by_contra hc
        exact h ⟨hA, h1, not_lt.mp hc⟩
      have h3 : (2 : ℝ) * (w : ℝ) ≤ (distToComp A x : ℝ) := by exact_mod_cast h2.le
      have h4 : (1 : ℝ) ≤ (distToComp A x : ℝ) / (w : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (distToComp A x : ℝ) / (w : ℝ) := (le_div_iff₀ hw0).mpr h3
        linarith
      unfold gasAngle clamp01
      rw [if_neg hA, min_eq_right (h4.trans (le_max_left _ _)), mul_one]
    · left
      have h0 : distToComp A x = 0 := by omega
      refine ⟨?_, fun hx => h1 ((distToComp_pos_iff hA x).mpr hx)⟩
      unfold gasAngle clamp01
      rw [if_neg hA, h0, Nat.cast_zero, zero_div, max_eq_right (by norm_num),
        min_eq_left zero_le_one, mul_zero]

private theorem gasAngle_of_notMem {d L w : ℕ} [NeZero L] (hw : 1 ≤ w)
    (A : Finset (Torus d L)) (x : Torus d L) (h : x ∉ A) : gasAngle A w x = 0 := by
  have hA : A ≠ Finset.univ := fun e => h (by rw [e]; exact Finset.mem_univ _)
  have h1 : ¬ inLayer A (2 * w) x := fun hl => h ((distToComp_pos_iff hA x).mp hl.2.1)
  rcases gasAngle_of_not_layer hw A x h1 with h2 | h2
  · exact h2.1
  · exfalso
    have h0 : distToComp A x = 0 := by
      by_contra hc
      exact h ((distToComp_pos_iff hA x).mp (by omega))
    unfold gasAngle clamp01 at h2
    rw [if_neg hA, h0, Nat.cast_zero, zero_div, max_eq_right (by norm_num),
      min_eq_left zero_le_one, mul_zero] at h2
    have := Real.pi_pos
    linarith

/-- Neighbours have nearly the same angle, and the same angle outside the layer. -/
private theorem gasAngle_step {d L w : ℕ} [NeZero L] (hw : 1 ≤ w) (A : Finset (Torus d L))
    {x y : Torus d L} (h : torusAdj x y) :
    (gasAngle A w x - gasAngle A w y) ^ 2 ≤
      4 / (w : ℝ) ^ 2 * (if inLayer A (2 * w) x then 1 else 0) := by
  have hw0 : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  by_cases hA : A = Finset.univ
  · have e : gasAngle A w x = gasAngle A w y := by
      unfold gasAngle
      rw [if_pos hA, if_pos hA]
    rw [e, sub_self]
    have : (0 : ℝ) ≤ 4 / (w : ℝ) ^ 2 * (if inLayer A (2 * w) x then 1 else 0) :=
      mul_nonneg (by positivity) (by split_ifs <;> norm_num)
    simpa using this
  have h1 := distToComp_step hA h
  have h2 := distToComp_step hA (torusAdj_symm_reg h)
  by_cases hl : inLayer A (2 * w) x
  · rw [if_pos hl, mul_one]
    have hinv : (0 : ℝ) ≤ 1 / (w : ℝ) := by positivity
    have c1 : (distToComp A x : ℝ) / (w : ℝ) - 1 ≤
        ((distToComp A y : ℝ) / (w : ℝ) - 1) + 1 / (w : ℝ) := by
      have : (distToComp A x : ℝ) ≤ (distToComp A y : ℝ) + 1 := by exact_mod_cast h1
      have := (div_le_div_iff_of_pos_right hw0).mpr this
      rw [add_div] at this
      linarith
    have c2 : (distToComp A y : ℝ) / (w : ℝ) - 1 ≤
        ((distToComp A x : ℝ) / (w : ℝ) - 1) + 1 / (w : ℝ) := by
      have : (distToComp A y : ℝ) ≤ (distToComp A x : ℝ) + 1 := by exact_mod_cast h2
      have := (div_le_div_iff_of_pos_right hw0).mpr this
      rw [add_div] at this
      linarith
    have k1 := clamp01_sub_le hinv c1
    have k2 := clamp01_sub_le hinv c2
    unfold gasAngle
    rw [if_neg hA, if_neg hA, ← mul_sub, mul_pow]
    have k3 : (clamp01 ((distToComp A x : ℝ) / (w : ℝ) - 1) -
        clamp01 ((distToComp A y : ℝ) / (w : ℝ) - 1)) ^ 2 ≤ (1 / (w : ℝ)) ^ 2 :=
      sq_le_sq' (by linarith) (by linarith)
    have k4 : (Real.pi / 2) ^ 2 ≤ 4 := by
      have a1 := Real.pi_pos
      have a2 := Real.pi_le_four
      nlinarith
    calc _ ≤ 4 * (1 / (w : ℝ)) ^ 2 := mul_le_mul k4 k3 (sq_nonneg _) (by norm_num)
      _ = 4 / (w : ℝ) ^ 2 := by rw [div_pow, one_pow, mul_one_div]
  · rw [if_neg hl, mul_zero]
    have key : gasAngle A w x = gasAngle A w y := by
      by_cases hx1 : 1 ≤ distToComp A x
      · have hx2 : 2 * w < distToComp A x := by
          by_contra hc
          exact hl ⟨hA, hx1, not_lt.mp hc⟩
        have hbig : ∀ z, 2 * w ≤ distToComp A z → gasAngle A w z = Real.pi / 2 := by
          intro z hz
          have h3 : (2 : ℝ) * (w : ℝ) ≤ (distToComp A z : ℝ) := by exact_mod_cast hz
          have h4 : (1 : ℝ) ≤ (distToComp A z : ℝ) / (w : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (distToComp A z : ℝ) / (w : ℝ) := (le_div_iff₀ hw0).mpr h3
            linarith
          unfold gasAngle clamp01
          rw [if_neg hA, min_eq_right (h4.trans (le_max_left _ _)), mul_one]
        rw [hbig x hx2.le, hbig y (by omega)]
      · have hsmall : ∀ z, distToComp A z ≤ w → gasAngle A w z = 0 := by
          intro z hz
          have h3 : (distToComp A z : ℝ) ≤ (w : ℝ) := by exact_mod_cast hz
          have h4 : (distToComp A z : ℝ) / (w : ℝ) - 1 ≤ 0 := by
            have := (div_le_one hw0).mpr h3
            linarith
          unfold gasAngle clamp01
          rw [if_neg hA, max_eq_right h4, min_eq_left zero_le_one, mul_zero]
        rw [hsmall x (by omega), hsmall y (by omega)]
    rw [key, sub_self]
    norm_num

/-- The remaining cutoff. -/
private noncomputable def restCut {d L : ℕ} [NeZero L] (A B : Finset (Torus d L)) (w : ℕ)
    (x : Torus d L) : ℝ :=
  if x ∈ heavyInterior B then 0 else Real.cos (gasAngle A w x)

private theorem cos_angle_mem {d L : ℕ} [NeZero L] (A : Finset (Torus d L)) (w : ℕ)
    (x : Torus d L) : 0 ≤ Real.cos (gasAngle A w x) ∧ Real.cos (gasAngle A w x) ≤ 1 := by
  have h := gasAngle_mem A w x
  exact ⟨Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) h.2,
    Real.cos_le_one _⟩

private theorem sin_angle_mem {d L : ℕ} [NeZero L] (A : Finset (Torus d L)) (w : ℕ)
    (x : Torus d L) : 0 ≤ Real.sin (gasAngle A w x) ∧ Real.sin (gasAngle A w x) ≤ 1 := by
  have h := gasAngle_mem A w x
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [Real.pi_pos]), Real.sin_le_one _⟩

private theorem restCut_mem {d L : ℕ} [NeZero L] (A B : Finset (Torus d L)) (w : ℕ)
    (x : Torus d L) : restCut A B w x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold restCut
  split_ifs
  · exact ⟨le_refl _, zero_le_one⟩
  · exact cos_angle_mem A w x

private theorem cut_sum {d L : ℕ} [NeZero L] (A B : Finset (Torus d L)) (w : ℕ)
    (hB : ∀ x ∈ B, Real.sin (gasAngle A w x) = 0) (x : Torus d L) :
    Real.sin (gasAngle A w x) ^ 2 + indR (heavyInterior B) x + restCut A B w x ^ 2 = 1 := by
  unfold indR restCut
  by_cases hx : x ∈ heavyInterior B
  · rw [if_pos hx, if_pos hx, hB x (heavyInterior_subset B hx)]
    norm_num
  · rw [if_neg hx, if_neg hx, add_zero]
    exact Real.sin_sq_add_cos_sq _

private theorem card_adj_le {d L : ℕ} [NeZero L] (x : Torus d L) :
    ((Finset.univ : Finset (Torus d L)).filter fun y => torusAdj x y).card ≤ 2 * d := by
  classical
  have h1 : ((Finset.univ : Finset (Torus d L)).filter fun y => torusAdj x y) ⊆
      ((Finset.univ : Finset (Fin d)).image fun j => Function.update x j (x j + 1)) ∪
      ((Finset.univ : Finset (Fin d)).image fun j => Function.update x j (x j - 1)) := by
    intro y hy
    obtain ⟨j, h1, h2⟩ := (Finset.mem_filter.mp hy).2
    have key : ∀ a, y j = a → Function.update x j a = y := by
      intro a ha
      funext i
      by_cases hi : i = j
      · subst hi
        rw [Function.update_self, ha]
      · rw [Function.update_of_ne hi, h1 i hi]
    rcases h2 with h2 | h2
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, key _ h2⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, key _ ?_⟩)
      rw [h2]
      ring
  refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
  have a1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin d)))
    (f := fun j => Function.update x j (x j + 1))
  have a2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin d)))
    (f := fun j => Function.update x j (x j - 1))
  rw [Finset.card_univ, Fintype.card_fin] at a1 a2
  omega

private theorem inLayer_of_interior_change {d L : ℕ} [NeZero L] (B : Finset (Torus d L))
    {x y : Torus d L} (h : torusAdj x y)
    (hxy : ¬ (x ∈ heavyInterior B ↔ y ∈ heavyInterior B)) : inLayer B 2 x := by
  by_cases hB : B = Finset.univ
  · exfalso
    refine hxy ?_
    unfold heavyInterior
    rw [if_pos hB]
    exact ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩
  · have hm : ∀ z, z ∈ heavyInterior B ↔ 2 ≤ distToComp B z := by
      intro z
      unfold heavyInterior
      rw [if_neg hB, Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
    rw [hm, hm] at hxy
    have h1 := distToComp_step hB h
    have h2 := distToComp_step hB (torusAdj_symm_reg h)
    exact ⟨hB, by omega, by omega⟩

private theorem ims_step {d L w : ℕ} [NeZero L] (hw : 1 ≤ w) (A B : Finset (Torus d L))
    (hB : ∀ x ∈ B, Real.sin (gasAngle A w x) = 0) {x y : Torus d L} (h : torusAdj x y) :
    (Real.sin (gasAngle A w x) - Real.sin (gasAngle A w y)) ^ 2 +
        (indR (heavyInterior B) x - indR (heavyInterior B) y) ^ 2 +
        (restCut A B w x - restCut A B w y) ^ 2 ≤
      4 / (w : ℝ) ^ 2 * (if inLayer A (2 * w) x then 1 else 0) +
        3 * (if inLayer B 2 x then 1 else 0) := by
  have p1 : (0 : ℝ) ≤ 4 / (w : ℝ) ^ 2 * (if inLayer A (2 * w) x then 1 else 0) :=
    mul_nonneg (by positivity) (by split_ifs <;> norm_num)
  have p2 : (0 : ℝ) ≤ 3 * (if inLayer B 2 x then 1 else 0) :=
    mul_nonneg (by norm_num) (by split_ifs <;> norm_num)
  by_cases hxy : x ∈ heavyInterior B ↔ y ∈ heavyInterior B
  · by_cases hx : x ∈ heavyInterior B
    · have hy := hxy.mp hx
      unfold indR restCut
      rw [if_pos hx, if_pos hy, if_pos hx, if_pos hy, hB x (heavyInterior_subset B hx),
        hB y (heavyInterior_subset B hy)]
      have e0 : ((0 : ℝ) - 0) ^ 2 + (1 - 1) ^ 2 + (0 - 0) ^ 2 = 0 := by norm_num
      rw [e0]
      exact add_nonneg p1 p2
    · have hy : y ∉ heavyInterior B := fun hy => hx (hxy.mpr hy)
      have h1 := gasAngle_step hw A h
      unfold indR restCut
      rw [if_neg hx, if_neg hy, if_neg hx, if_neg hy]
      have h2 := Real.sin_sq_add_cos_sq (gasAngle A w x)
      have h3 := Real.sin_sq_add_cos_sq (gasAngle A w y)
      have h4 := Real.cos_sub (gasAngle A w x) (gasAngle A w y)
      have h5 := Real.one_sub_sq_div_two_le_cos (x := gasAngle A w x - gasAngle A w y)
      nlinarith
  · have hl := inLayer_of_interior_change B h hxy
    rw [if_pos hl]
    have a1 := sin_angle_mem A w x
    have a2 := sin_angle_mem A w y
    have a3 := restCut_mem A B w x
    have a4 := restCut_mem A B w y
    have a5 : ∀ z, 0 ≤ indR (heavyInterior B) z ∧ indR (heavyInterior B) z ≤ 1 := by
      intro z
      unfold indR
      split_ifs <;> norm_num
    have key : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → (u - v) ^ 2 ≤ 1 := by
      intro u v h1 h2 h3 h4
      nlinarith
    have b1 := key _ _ a1.1 a1.2 a2.1 a2.2
    have b2 := key _ _ (a5 x).1 (a5 x).2 (a5 y).1 (a5 y).2
    have b3 := key _ _ a3.1 a3.2 a4.1 a4.2
    linarith

private theorem imsWeight_le {d L w : ℕ} [NeZero L] (hw : 1 ≤ w) (A B : Finset (Torus d L))
    (hB : ∀ x ∈ B, Real.sin (gasAngle A w x) = 0) (x : Torus d L) :
    imsWeight (fun x => Real.sin (gasAngle A w x)) (indR (heavyInterior B)) (restCut A B w) x ≤
      (2 * (d : ℝ)) * (4 / (w : ℝ) ^ 2 * (if inLayer A (2 * w) x then 1 else 0) +
        3 * (if inLayer B 2 x then 1 else 0)) := by
  unfold imsWeight
  rw [← Finset.sum_filter]
  refine (Finset.sum_le_sum fun y hy => ims_step hw A B hB (Finset.mem_filter.mp hy).2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (by exact_mod_cast card_adj_le x) ?_
  exact add_nonneg (mul_nonneg (by positivity) (by split_ifs <;> norm_num))
    (mul_nonneg (by norm_num) (by split_ifs <;> norm_num))

/-- The bonds of `W` weighted with a function of the light end point. -/
private noncomputable def bondSum {d L : ℕ} [NeZero L] (W : Finset (Torus d L))
    (u : Torus d L → ℝ) : ℝ :=
  ∑ x : Torus d L, ∑ y : Torus d L, if x ∉ W ∧ y ∈ W ∧ torusAdj x y then u x else 0

/-- The surface terms split into a gain on `Y`, where `ψ = 1`, and losses in the two layers. -/
private theorem surface_terms_ge {d L w : ℕ} [NeZero L] (hw : 1 ≤ w) (A B W Y : Finset (Torus d L))
    (hB : ∀ x ∈ B, Real.sin (gasAngle A w x) = 0) (hY : ∀ x ∈ Y, restCut A B w x = 1)
    (g : Torus d L → ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (c p : ℝ) (hc : 0 ≤ c) (hp : 0 ≤ p) :
    c / 2 * bondSum W (indR Y) + 1 / 2 * ∑ x ∈ W, indR Y x * g x -
        (c * bondSum W (fun x => if inLayer A (2 * w) x then 1 else 0) +
          4 * (d : ℝ) / (w : ℝ) ^ 2 * ∑ x : Torus d L, (if inLayer A (2 * w) x then 1 else 0)) -
        (3 * (d : ℝ) * ∑ x : Torus d L, g x * (if inLayer B 2 x then 1 else 0) +
          p * ∑ x : Torus d L, (if x ∈ W then 0 else if inLayer B 2 x then 1 else 0)) ≤
      c * bondGain (restCut A B w) W + (1 / 2) * ∑ x ∈ W, restCut A B w x ^ 2 * g x -
        (1 / 2) * ∑ x : Torus d L, g x * imsWeight (fun x => Real.sin (gasAngle A w x))
          (indR (heavyInterior B)) (restCut A B w) x -
        p * ((((B \ heavyInterior B) \ W).card : ℕ) : ℝ) := by
  have e1 : 1 / 2 * bondSum W (indR Y) -
      bondSum W (fun x => if inLayer A (2 * w) x then 1 else 0) ≤ bondGain (restCut A B w) W := by
    unfold bondSum bondGain
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hb : x ∉ W ∧ y ∈ W ∧ torusAdj x y
    · rw [if_pos hb, if_pos hb, if_pos hb]
      beta_reduce
      by_cases hx : x ∈ Y
      · unfold indR
        rw [hY x hx, if_pos hx]
        split_ifs <;> norm_num
      · unfold indR
        rw [if_neg hx]
        by_cases hl : inLayer A (2 * w) x
        · rw [if_pos hl]
          nlinarith [sq_nonneg (restCut A B w x ^ 2 - 1 / 4)]
        · rw [if_neg hl]
          have h01 : restCut A B w x = 0 ∨ restCut A B w x = 1 := by
            unfold restCut
            split_ifs with hx2
            · exact Or.inl rfl
            · rcases gasAngle_of_not_layer hw A x hl with h | h
              · rw [h.1]
                exact Or.inr Real.cos_zero
              · rw [h]
                exact Or.inl Real.cos_pi_div_two
          rcases h01 with h | h <;> rw [h] <;> norm_num
    · rw [if_neg hb, if_neg hb, if_neg hb]
      norm_num
  have e2 : ∑ x ∈ W, indR Y x * g x ≤ ∑ x ∈ W, restCut A B w x ^ 2 * g x := by
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (hg x).1
    unfold indR
    split_ifs with hx
    · rw [hY x hx]
      norm_num
    · exact sq_nonneg _
  have e3 : ∑ x : Torus d L, g x * imsWeight (fun x => Real.sin (gasAngle A w x))
      (indR (heavyInterior B)) (restCut A B w) x ≤
      8 * (d : ℝ) / (w : ℝ) ^ 2 * ∑ x : Torus d L, (if inLayer A (2 * w) x then 1 else 0) +
      6 * (d : ℝ) * ∑ x : Torus d L, g x * (if inLayer B 2 x then 1 else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (imsWeight_le hw A B hB x) (hg x).1
    refine h1.trans ?_
    obtain ⟨l, hl⟩ : ∃ l : ℝ, l = if inLayer A (2 * w) x then 1 else 0 := ⟨_, rfl⟩
    obtain ⟨l', hl'⟩ : ∃ l' : ℝ, l' = if inLayer B 2 x then 1 else 0 := ⟨_, rfl⟩
    rw [← hl, ← hl']
    have hl0 : 0 ≤ l := by rw [hl]; split_ifs <;> norm_num
    have h2 : 0 ≤ (8 * (d : ℝ) / (w : ℝ) ^ 2 * l) * (1 - g x) :=
      mul_nonneg (mul_nonneg (by positivity) hl0) (by linarith [(hg x).2])
    have h3 : g x * (2 * (d : ℝ) * (4 / (w : ℝ) ^ 2 * l + 3 * l')) =
        8 * (d : ℝ) / (w : ℝ) ^ 2 * l * g x + 6 * (d : ℝ) * (g x * l') := by ring
    rw [h3]
    linarith
  have e4 : ((((B \ heavyInterior B) \ W).card : ℕ) : ℝ) ≤
      ∑ x : Torus d L, (if x ∈ W then 0 else if inLayer B 2 x then 1 else 0) := by
    have h1 : ((((B \ heavyInterior B) \ W).card : ℕ) : ℝ) =
        ∑ x : Torus d L, if x ∈ (B \ heavyInterior B) \ W then (1 : ℝ) else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ (B \ heavyInterior B) \ W
    · obtain ⟨hx1, hxW⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hxB, hxI⟩ := Finset.mem_sdiff.mp hx1
      have hl : inLayer B 2 x := by
        unfold heavyInterior at hxI
        by_cases hBu : B = Finset.univ
        · rw [if_pos hBu] at hxI
          exact absurd (Finset.mem_univ _) hxI
        · rw [if_neg hBu, Finset.mem_filter] at hxI
          refine ⟨hBu, (distToComp_pos_iff hBu x).mpr hxB, ?_⟩
          by_contra hc
          exact hxI ⟨Finset.mem_univ _, by omega⟩
      rw [if_pos hx, if_neg hxW, if_pos hl]
    · rw [if_neg hx]
      split_ifs <;> norm_num
  have f1 := mul_le_mul_of_nonneg_left e1 hc
  have f4 := mul_le_mul_of_nonneg_left e4 hp
  have r1 : 8 * (d : ℝ) / (w : ℝ) ^ 2 = 2 * (4 * (d : ℝ) / (w : ℝ) ^ 2) := by ring
  rw [r1] at e3
  linarith

/-! ### Averages over the shifts -/

private theorem sum_card_cubes_eq {d L t : ℕ} [NeZero L] [NeZero (L / t)] (ht : t ∣ L)
    (J : Finset (Torus d (L / t))) (S : Finset (Torus d L)) :
    ∑ q ∈ J, ((S ∩ cubeSites L t q).card : ℝ) =
      ∑ x ∈ S, if gridCube t x ∈ J then (1 : ℝ) else 0 := by
  have h1 : ∀ q ∈ J, ((S ∩ cubeSites L t q).card : ℝ) =
      ∑ x ∈ S, if gridCube t x = q then (1 : ℝ) else 0 := by
    intro q _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext x
    rw [Finset.mem_inter, Finset.mem_filter, mem_cubeSites_iff_reg ht]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact Finset.sum_ite_eq J (gridCube t x) fun _ => (1 : ℝ)

private theorem card_cubeSites_le_reg {d L t : ℕ} [NeZero L] [NeZero (L / t)] (ht : t ∣ L)
    (ht0 : 0 < t) (q : Torus d (L / t)) : (cubeSites L t q).card ≤ (2 * t) ^ d := by
  classical
  have h0 : cubeShift q (fun _ => 0) = q := by
    funext j
    show (((q j).val + (0 : Fin 2).val : ℕ) : ZMod (L / t)) = q j
    exact ZMod.natCast_zmod_val (q j)
  have h1 : cubeSites L t q ⊆
      (Finset.univ : Finset (Fin d → Fin (2 * t))).image (boxSite L t q) := by
    intro x hx
    obtain ⟨v, hv⟩ := exists_boxSite_eq ht ht0 q (fun _ => 0) x (by rw [h0]; exact hx)
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, hv⟩
  refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans ?_)
  simp

/-- The number of sites over a set of cubes. -/
private theorem sum_over_cubes_le {d L t : ℕ} [NeZero L] [NeZero (L / t)] (ht : t ∣ L)
    (ht0 : 0 < t) (J : Finset (Torus d (L / t))) (S : Finset (Torus d L)) {θ : ℝ}
    (hθ : 0 ≤ θ) (h : ∀ q ∈ J, ((S ∩ cubeSites L t q).card : ℝ) ≤
      θ * ((cubeSites (d := d) L t q).card : ℝ)) :
    (∑ x ∈ S, if gridCube t x ∈ J then (1 : ℝ) else 0) ≤
      (J.card : ℝ) * (θ * (((2 * t) ^ d : ℕ) : ℝ)) := by
  rw [← sum_card_cubes_eq ht, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun q hq => (h q hq).trans ?_
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_cubeSites_le_reg ht ht0 q)) hθ

/-- The density penalty of a region that is rich in one kind of particles. -/
private theorem penalty_le {d L s : ℕ} [NeZero L] [NeZero (L / s)] (hs : s ∣ L) (hs0 : 0 < s)
    (O : Finset (Torus d (L / s))) (P : Finset (Torus d L) → ℝ) (hP0 : ∀ W, 0 ≤ P W)
    (hP1 : ∑ W, P W = 1) (S : Finset (Torus d L) → Finset (Torus d L)) (b : ℝ) (hb : 0 ≤ b)
    (hin : ∀ W, 0 < P W → ∑ q ∈ innerCubes O, ((S W ∩ cubeSites L s q).card : ℝ) ≤
      2 * b * ∑ q ∈ innerCubes O, ((cubeSites (d := d) L s q).card : ℝ))
    (hbd : ∀ W, 0 < P W → ∀ q ∈ boundaryCubes O, ((S W ∩ cubeSites L s q).card : ℝ) ≤
      b * ((cubeSites (d := d) L s q).card : ℝ))
    (Sh : Finset (Torus d L)) (hSh : 0 < Sh.card) (u : Torus d L → Torus d L → ℝ)
    (hu0 : ∀ τ x, 0 ≤ u τ x) (hu1 : ∀ τ x, u τ x ≤ 1)
    (hui : ∀ τ ∈ Sh, ∀ x, gridCube s x ∈ innerCubes O → u τ x = 1)
    (huo : ∀ τ ∈ Sh, ∀ x, gridCube s x ∉ innerCubes O → gridCube s x ∉ boundaryCubes O →
      u τ x = 0) :
    max 0 ((∑ τ ∈ Sh, ∑ W, P W * ∑ x ∈ S W, u τ x) / (Sh.card : ℝ) -
        3 * b * ((∑ τ ∈ Sh, ∑ x : Torus d L, u τ x) / (Sh.card : ℝ))) ≤
      ((boundaryCubes O).card : ℝ) * (b * (((2 * s) ^ d : ℕ) : ℝ)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ((boundaryCubes O).card : ℝ) * (b * (((2 * s) ^ d : ℕ) : ℝ)) :=
    ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  rw [← hm]
  have hn : (0 : ℝ) < (Sh.card : ℝ) := Nat.cast_pos.mpr hSh
  have key : ∀ τ ∈ Sh, ∀ W, 0 < P W → ∑ x ∈ S W, u τ x ≤ 3 * b * ∑ x : Torus d L, u τ x + m := by
    intro τ hτ W hW
    have h1 : ∑ x ∈ S W, u τ x ≤ (∑ x ∈ S W, if gridCube s x ∈ innerCubes O then (1 : ℝ) else 0) +
        ∑ x ∈ S W, if gridCube s x ∈ boundaryCubes O then (1 : ℝ) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases h2 : gridCube s x ∈ innerCubes O
      · rw [if_pos h2]
        have : (0 : ℝ) ≤ if gridCube s x ∈ boundaryCubes O then (1 : ℝ) else 0 := by
          split_ifs <;> norm_num
        linarith [hu1 τ x]
      · by_cases h3 : gridCube s x ∈ boundaryCubes O
        · rw [if_neg h2, if_pos h3]
          linarith [hu1 τ x]
        · rw [if_neg h2, if_neg h3, huo τ hτ x h2 h3]
          norm_num
    have h2 := hin W hW
    have h3 : ∑ q ∈ innerCubes O, ((cubeSites (d := d) L s q).card : ℝ) ≤
        ∑ x : Torus d L, u τ x := by
      have h4 := sum_card_cubes_eq hs (innerCubes O) (Finset.univ : Finset (Torus d L))
      simp only [Finset.univ_inter] at h4
      rw [h4]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with h5
      · rw [hui τ hτ x h5]
      · exact hu0 τ x
    have h0 : 0 ≤ ∑ q ∈ innerCubes O, ((cubeSites (d := d) L s q).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    rw [sum_card_cubes_eq hs] at h2
    have h5 := sum_over_cubes_le hs hs0 (boundaryCubes O) (S W) hb (hbd W hW)
    rw [← hm] at h5
    have h6 := mul_le_mul_of_nonneg_left h3 hb
    have h7 := mul_nonneg hb h0
    nlinarith
  refine max_le hm0 ?_
  have h1 : ∀ τ ∈ Sh, ∑ W, P W * ∑ x ∈ S W, u τ x ≤ 3 * b * ∑ x : Torus d L, u τ x + m := by
    intro τ hτ
    calc ∑ W, P W * ∑ x ∈ S W, u τ x
        ≤ ∑ W, P W * (3 * b * ∑ x : Torus d L, u τ x + m) := by
          refine Finset.sum_le_sum fun W _ => ?_
          rcases (hP0 W).eq_or_lt with h0 | h0
          · rw [← h0, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (key τ hτ W h0) h0.le
      _ = 3 * b * ∑ x : Torus d L, u τ x + m := by rw [← Finset.sum_mul, hP1, one_mul]
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h2
  rw [← mul_div_assoc, ← sub_div, div_le_iff₀ hn]
  linarith

/-- One shift is at least as good as the mean. -/
private theorem pick_shift {ι : Type*} (Sh : Finset ι) (hSh : 0 < Sh.card) (a F g : ι → ℝ)
    (Φ e G : ℝ) (h : Φ * ((∑ τ ∈ Sh, a τ) / (Sh.card : ℝ)) - e ≤ (∑ τ ∈ Sh, F τ) / (Sh.card : ℝ))
    (hg : ∑ τ ∈ Sh, g τ ≤ (Sh.card : ℝ) * G) :
    ∃ τ ∈ Sh, Φ * a τ + g τ - (e + G) ≤ F τ := by
  have hn : (0 : ℝ) < (Sh.card : ℝ) := Nat.cast_pos.mpr hSh
  refine Finset.exists_le_of_sum_le (Finset.card_pos.mp hSh) ?_
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul]
  rw [le_div_iff₀ hn, sub_mul, mul_assoc, div_mul_cancel₀ _ hn.ne'] at h
  linarith

private theorem bondSum_mono {d L : ℕ} [NeZero L] (W : Finset (Torus d L))
    {u v : Torus d L → ℝ} (h : ∀ x, u x ≤ v x) : bondSum W u ≤ bondSum W v := by
  unfold bondSum
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  split_ifs
  · exact h x
  · exact le_refl _

private theorem sum_bondSum {d L : ℕ} [NeZero L] {ι : Type*} (Sh : Finset ι)
    (W : Finset (Torus d L)) (u : ι → Torus d L → ℝ) :
    ∑ τ ∈ Sh, bondSum W (u τ) = bondSum W fun x => ∑ τ ∈ Sh, u τ x := by
  unfold bondSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rfl
  · exact Finset.sum_const_zero

private theorem bondSum_mul {d L : ℕ} [NeZero L] (W : Finset (Torus d L)) (a : ℝ)
    (u : Torus d L → ℝ) : bondSum W (fun x => a * u x) = a * bondSum W u := by
  unfold bondSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rfl
  · rw [mul_zero]

private theorem bondSum_eq_card {d L : ℕ} [NeZero L] (W : Finset (Torus d L))
    (p : Torus d L → Prop) [DecidablePred p] :
    bondSum W (fun x => if p x then 1 else 0) =
      ((((Finset.univ : Finset (Torus d L)).product Finset.univ).filter
        fun e : Torus d L × Torus d L =>
        e.1 ∉ W ∧ e.2 ∈ W ∧ torusAdj e.1 e.2 ∧ p e.1).card : ℝ) := by
  unfold bondSum
  rw [Finset.card_filter, Nat.cast_sum]
  refine Eq.trans ?_ (Finset.sum_product (Finset.univ : Finset (Torus d L)) Finset.univ _).symm
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  by_cases h : x ∉ W ∧ y ∈ W ∧ torusAdj x y
  · rw [if_pos h]
    by_cases hp : p x
    · rw [if_pos hp, if_pos ⟨h.1, h.2.1, h.2.2, hp⟩, Nat.cast_one]
    · rw [if_neg hp, if_neg (fun hc => hp hc.2.2.2), Nat.cast_zero]
  · rw [if_neg h, if_neg (fun hc => h ⟨hc.1, hc.2.1, hc.2.2.1⟩), Nat.cast_zero]

/-- The bonds that start in a set of cubes are counted by `bdryCardTouching`. -/
private theorem bondSum_cubes_le {d L t : ℕ} [NeZero L] [NeZero (L / t)] (ht : t ∣ L)
    (J : Finset (Torus d (L / t))) (W : Finset (Torus d L)) :
    bondSum W (fun x => if gridCube t x ∈ J then 1 else 0) ≤
      ∑ q ∈ J, (bdryCardTouching W (cubeSites L t q) : ℝ) := by
  classical
  rw [bondSum_eq_card, ← Nat.cast_sum]
  refine Nat.cast_le.mpr (le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le)
  intro e he
  obtain ⟨h0, h1, h2, h3, h4⟩ := Finset.mem_filter.mp he
  exact Finset.mem_biUnion.mpr ⟨gridCube t e.1, h4, Finset.mem_filter.mpr
    ⟨h0, h1, h2, h3, Or.inl ((mem_cubeSites_iff_reg ht _ _).mpr rfl)⟩⟩

/-- `bdryCardTouching` summed over cubes counts every bond at most twice. -/
private theorem touching_le_bondSum {d L t : ℕ} [NeZero L] [NeZero (L / t)] (ht : t ∣ L)
    (J : Finset (Torus d (L / t))) (W Y : Finset (Torus d L))
    (hY : ∀ x y, torusAdj x y → gridCube t x ∈ J ∨ gridCube t y ∈ J → x ∈ Y) :
    ∑ q ∈ J, (bdryCardTouching W (cubeSites L t q) : ℝ) ≤ 2 * bondSum W (indR Y) := by
  classical
  have e1 : ∀ q ∈ J, (bdryCardTouching W (cubeSites L t q) : ℝ) ≤
      bondSum W (fun x => if gridCube t x = q then 1 else 0) +
      ∑ x : Torus d L, ∑ y : Torus d L, if x ∉ W ∧ y ∈ W ∧ torusAdj x y then
        (if gridCube t y = q then (1 : ℝ) else 0) else 0 := by
    intro q _
    unfold bdryCardTouching bondSum
    rw [Finset.card_filter, Nat.cast_sum]
    refine le_trans (le_of_eq (Finset.sum_product (Finset.univ : Finset (Torus d L))
      Finset.univ _)) ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    dsimp only
    simp only [mem_cubeSites_iff_reg ht]
    by_cases h : x ∉ W ∧ y ∈ W ∧ torusAdj x y
    · rw [if_pos h, if_pos h]
      by_cases h1 : gridCube t x = q
      · rw [if_pos ⟨h.1, h.2.1, h.2.2, Or.inl h1⟩, if_pos h1]
        split_ifs <;> norm_num
      · by_cases h2 : gridCube t y = q
        · rw [if_pos ⟨h.1, h.2.1, h.2.2, Or.inr h2⟩, if_neg h1, if_pos h2]
          norm_num
        · rw [if_neg (fun hc => hc.2.2.2.elim h1 h2), if_neg h1, if_neg h2]
          norm_num
    · rw [if_neg h, if_neg h, if_neg (fun hc => h ⟨hc.1, hc.2.1, hc.2.2.1⟩)]
      norm_num
  refine (Finset.sum_le_sum e1).trans ?_
  rw [Finset.sum_add_distrib, two_mul]
  refine add_le_add ?_ ?_
  · rw [sum_bondSum]
    unfold bondSum
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    by_cases h : x ∉ W ∧ y ∈ W ∧ torusAdj x y
    · rw [if_pos h, if_pos h]
      beta_reduce
      rw [Finset.sum_ite_eq J (gridCube t x) fun _ => (1 : ℝ)]
      unfold indR
      by_cases h1 : gridCube t x ∈ J
      · rw [if_pos h1, if_pos (hY x y h.2.2 (Or.inl h1))]
      · rw [if_neg h1]
        split_ifs <;> norm_num
    · rw [if_neg h, if_neg h]
  · rw [Finset.sum_comm]
    unfold bondSum
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases h : x ∉ W ∧ y ∈ W ∧ torusAdj x y
    · simp only [if_pos h]
      rw [Finset.sum_ite_eq J (gridCube t y) fun _ => (1 : ℝ)]
      unfold indR
      by_cases h1 : gridCube t y ∈ J
      · rw [if_pos h1, if_pos (hY x y h.2.2 (Or.inr h1))]
      · rw [if_neg h1]
        split_ifs <;> norm_num
    · simp only [if_neg h]
      rw [Finset.sum_const_zero]

/-- Losses in the gas layer, summed over the shifts. -/
private theorem sum_gas_loss_le {d L s w : ℕ} [NeZero L] [NeZero (L / s)] (hd : 1 ≤ d)
    (hs : s ∣ L) (hs0 : 0 < s) (hws : 2 * w ≤ s) (O : Finset (Torus d (L / s)))
    (P : Finset (Torus d L) → ℝ) (hP0 : ∀ W, 0 ≤ P W) (hP1 : ∑ W, P W = 1) (c κ : ℝ)
    (hc : 0 ≤ c) (hκ : 0 ≤ κ) :
    ∑ τ ∈ shiftVectors d L s, ∑ W, P W *
        (c * bondSum W (fun x => if inLayer ((unionCubes L s O).image (· + τ)) (2 * w) x
            then 1 else 0) +
          κ * ∑ x : Torus d L, (if inLayer ((unionCubes L s O).image (· + τ)) (2 * w) x
            then 1 else 0)) ≤
      ((d * (2 * (2 * w) * s ^ (d - 1)) : ℕ) : ℝ) *
        (c * ∑ W, P W * ∑ q ∈ boundaryCubes O, (bdryCardTouching W (cubeSites L s q) : ℝ) +
          κ * (((boundaryCubes O).card : ℝ) * (1 * (((2 * s) ^ d : ℕ) : ℝ)))) := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((d * (2 * (2 * w) * s ^ (d - 1)) : ℕ) : ℝ) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; exact Nat.cast_nonneg _
  have hlay := fun x => sum_layer_le (R := 2 * w) hd hs hs0 hws O x
  rw [← hN] at hlay ⊢
  rw [Finset.sum_comm]
  have hW : ∀ W : Finset (Torus d L), ∑ τ ∈ shiftVectors d L s, P W *
        (c * bondSum W (fun x => if inLayer ((unionCubes L s O).image (· + τ)) (2 * w) x
            then 1 else 0) +
          κ * ∑ x : Torus d L, (if inLayer ((unionCubes L s O).image (· + τ)) (2 * w) x
            then 1 else 0)) ≤
      P W * (N * (c * ∑ q ∈ boundaryCubes O, (bdryCardTouching W (cubeSites L s q) : ℝ) +
          κ * (((boundaryCubes O).card : ℝ) * (1 * (((2 * s) ^ d : ℕ) : ℝ))))) := by
    intro W
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hP0 W)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_bondSum]
    have h1 : bondSum W (fun x => ∑ τ ∈ shiftVectors d L s,
        if inLayer ((unionCubes L s O).image (· + τ)) (2 * w) x then (1 : ℝ) else 0) ≤
        N * ∑ q ∈ boundaryCubes O, (bdryCardTouching W (cubeSites L s q) : ℝ) := by
      refine (bondSum_mono W hlay).trans ?_
      rw [bondSum_mul]
      exact mul_le_mul_of_nonneg_left (bondSum_cubes_le hs _ W) hN0
    have h2 : ∑ τ ∈ shiftVectors d L s, ∑ x : Torus d L,
        (if inLayer ((unionCubes L s O).image (· + τ)) (2 * w) x then (1 : ℝ) else 0) ≤
        N * (((boundaryCubes O).card : ℝ) * (1 * (((2 * s) ^ d : ℕ) : ℝ))) := by
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum fun x _ => hlay x).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hN0
      refine sum_over_cubes_le hs hs0 _ _ zero_le_one fun q _ => ?_
      rw [Finset.univ_inter, one_mul]
    have h3 := mul_le_mul_of_nonneg_left h1 hc
    have h4 := mul_le_mul_of_nonneg_left h2 hκ
    linarith
  refine (Finset.sum_le_sum fun W _ => hW W).trans (le_of_eq ?_)
  have h5 : ∀ W : Finset (Torus d L), P W * (N * (c * ∑ q ∈ boundaryCubes O,
      (bdryCardTouching W (cubeSites L s q) : ℝ) +
      κ * (((boundaryCubes O).card : ℝ) * (1 * (((2 * s) ^ d : ℕ) : ℝ))))) =
      N * (c * (P W * ∑ q ∈ boundaryCubes O, (bdryCardTouching W (cubeSites L s q) : ℝ))) +
      P W * (N * (κ * (((boundaryCubes O).card : ℝ) * (1 * (((2 * s) ^ d : ℕ) : ℝ))))) := by
    intro W
    ring
  simp only [h5]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hP1, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- Losses in the layer of the heavy region, summed over the shifts. -/
private theorem sum_heavy_loss_le {d L s : ℕ} [NeZero L] [NeZero (L / s)] (hd : 1 ≤ d)
    (hs : s ∣ L) (hs2 : 2 ≤ s) (O : Finset (Torus d (L / s)))
    (P : Finset (Torus d L) → ℝ) (hP0 : ∀ W, 0 ≤ P W) (hP1 : ∑ W, P W = 1)
    (g : Finset (Torus d L) → Torus d L → ℝ) (hg : ∀ W x, 0 ≤ g W x ∧ g W x ≤ 1)
    (b c p : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hbd : ∀ W, 0 < P W → ∀ q ∈ boundaryCubes O,
      (((Finset.univ \ W) ∩ cubeSites L s q).card : ℝ) ≤
        b * ((cubeSites (d := d) L s q).card : ℝ)) :
    ∑ τ ∈ shiftVectors d L s, ∑ W, P W *
        (c * ∑ x : Torus d L, g W x * (if inLayer ((unionCubes L s O).image (· + τ)) 2 x
            then 1 else 0) +
          p * ∑ x : Torus d L, (if x ∈ W then 0 else
            if inLayer ((unionCubes L s O).image (· + τ)) 2 x then 1 else 0)) ≤
      ((d * (2 * 2 * s ^ (d - 1)) : ℕ) : ℝ) *
        (c * ∑ W, P W * ∑ x ∈ W, (if gridCube s x ∈ boundaryCubes O then g W x else 0) +
          (c + p) * (((boundaryCubes O).card : ℝ) * (b * (((2 * s) ^ d : ℕ) : ℝ)))) := by
  classical
  have hs0 : 0 < s := by omega
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((d * (2 * 2 * s ^ (d - 1)) : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ((boundaryCubes O).card : ℝ) * (b * (((2 * s) ^ d : ℕ) : ℝ)) :=
    ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; exact Nat.cast_nonneg _
  have hlay := fun x => sum_layer_le (R := 2) hd hs hs0 hs2 O x
  rw [← hN] at hlay ⊢
  rw [← hm, Finset.sum_comm]
  have hW : ∀ W : Finset (Torus d L), ∑ τ ∈ shiftVectors d L s, P W *
        (c * ∑ x : Torus d L, g W x * (if inLayer ((unionCubes L s O).image (· + τ)) 2 x
            then 1 else 0) +
          p * ∑ x : Torus d L, (if x ∈ W then 0 else
            if inLayer ((unionCubes L s O).image (· + τ)) 2 x then 1 else 0)) ≤
      P W * (N * (c * ∑ x ∈ W, (if gridCube s x ∈ boundaryCubes O then g W x else 0) +
          (c + p) * m)) := by
    intro W
    rcases (hP0 W).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      exact le_of_eq (Finset.sum_eq_zero fun _ _ => zero_mul _)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hP0 W)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h2 : ∑ τ ∈ shiftVectors d L s, ∑ x : Torus d L, (if x ∈ W then (0 : ℝ) else
        if inLayer ((unionCubes L s O).image (· + τ)) 2 x then 1 else 0) ≤ N * m := by
      rw [Finset.sum_comm]
      have h3 : ∀ x : Torus d L, ∑ τ ∈ shiftVectors d L s, (if x ∈ W then (0 : ℝ) else
          if inLayer ((unionCubes L s O).image (· + τ)) 2 x then 1 else 0) ≤
          N * (if x ∈ Finset.univ \ W then (if gridCube s x ∈ boundaryCubes O then 1 else 0)
            else 0) := by
        intro x
        by_cases hx : x ∈ W
        · simp [hx]
        · have hx' : x ∈ Finset.univ \ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
          simp only [if_neg hx, if_pos hx']
          exact hlay x
      refine (Finset.sum_le_sum fun x _ => h3 x).trans ?_
      rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
      refine mul_le_mul_of_nonneg_left ?_ hN0
      rw [hm]
      exact sum_over_cubes_le hs hs0 _ _ hb (hbd W h0)
    have h1 : ∑ τ ∈ shiftVectors d L s, ∑ x : Torus d L,
        g W x * (if inLayer ((unionCubes L s O).image (· + τ)) 2 x then (1 : ℝ) else 0) ≤
        N * (∑ x ∈ W, if gridCube s x ∈ boundaryCubes O then g W x else 0) + N * m := by
      refine le_trans ?_ (add_le_add (le_refl _) h2)
      rw [Finset.sum_comm, Finset.sum_comm (s := shiftVectors d L s), Finset.mul_sum]
      have h4 : ∑ x ∈ W, N * (if gridCube s x ∈ boundaryCubes O then g W x else 0) =
          ∑ x : Torus d L, if x ∈ W then
            N * (if gridCube s x ∈ boundaryCubes O then g W x else 0) else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [h4, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : x ∈ W
      · simp only [if_pos hx, Finset.sum_const_zero, add_zero]
        rw [← Finset.mul_sum]
        refine (mul_le_mul_of_nonneg_left (hlay x) (hg W x).1).trans (le_of_eq ?_)
        split_ifs <;> ring
      · simp only [if_neg hx, zero_add]
        refine Finset.sum_le_sum fun τ _ => ?_
        refine mul_le_of_le_one_left ?_ (hg W x).2
        split_ifs <;> norm_num
    have h3 := mul_le_mul_of_nonneg_left h1 hc
    have h4 := mul_le_mul_of_nonneg_left h2 hp
    linarith
  refine (Finset.sum_le_sum fun W _ => hW W).trans (le_of_eq ?_)
  have h5 : ∀ W : Finset (Torus d L), P W * (N * (c * ∑ x ∈ W,
      (if gridCube s x ∈ boundaryCubes O then g W x else 0) + (c + p) * m)) =
      N * (c * (P W * ∑ x ∈ W, (if gridCube s x ∈ boundaryCubes O then g W x else 0))) +
      P W * (N * ((c + p) * m)) := by
    intro W
    ring
  simp only [h5]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hP1, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-! ### Auxiliary bounds for `leaf_region_choice` -/

private theorem dm_diag_le_one_reg {d L : ℕ} [NeZero L]
    {Γ : Matrix (Torus d L) (Torus d L) ℂ} (hΓ : IsOneParticleDM Γ) (x : Torus d L) :
    (Γ x x).re ≤ 1 := by
  have h : (0 : ℂ) ≤ (1 - Γ) x x := hΓ.2.diag_nonneg
  have hre : 0 ≤ ((1 - Γ) x x).re := (Complex.le_def.mp h).1
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at hre
  linarith

private theorem levelSide_dvd_succ_reg (s : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    levelSide s j ∣ levelSide s (j + 1) := by
  cases j with
  | zero => omega
  | succ m => exact ⟨levelSide s (m + 1), by simp [levelSide, sq]⟩

private theorem levelSide_dvd_of_le_reg (s : ℕ) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    levelSide s i ∣ levelSide s j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact dvd_refl _
    · have hij' : i ≤ j := Nat.le_of_lt_succ hlt
      exact dvd_trans (ih hij') (levelSide_dvd_succ_reg s (le_trans hi hij'))

private theorem bdryCardTouching_le {d L : ℕ} [NeZero L] (W Q : Finset (Torus d L)) :
    (bdryCardTouching W Q : ℝ) ≤ 4 * (d : ℝ) * (Q.card : ℝ) := by
  classical
  have hsub : ((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
      p.1 ∉ W ∧ p.2 ∈ W ∧ torusAdj p.1 p.2 ∧ (p.1 ∈ Q ∨ p.2 ∈ Q)) ⊆
      (Q.biUnion fun x => ((Finset.univ : Finset (Torus d L)).filter (torusAdj x)).image (x, ·)) ∪
      (Q.biUnion fun y => ((Finset.univ : Finset (Torus d L)).filter (torusAdj y)).image (·, y)) := by
    intro p hp
    obtain ⟨-, -, -, hadj, hQ⟩ := Finset.mem_filter.mp hp
    rcases hQ with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p.1, h1,
        Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p.2, h2,
        Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, torusAdj_symm_reg hadj⟩, rfl⟩⟩)
  have h1 : (Q.biUnion fun x =>
      ((Finset.univ : Finset (Torus d L)).filter (torusAdj x)).image (x, ·)).card ≤
      Q.card * (2 * d) := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ x ∈ Q, (((Finset.univ : Finset (Torus d L)).filter (torusAdj x)).image (x, ·)).card
        ≤ ∑ _x ∈ Q, 2 * d := Finset.sum_le_sum fun x _ =>
          Finset.card_image_le.trans (card_adj_le x)
      _ = Q.card * (2 * d) := by rw [Finset.sum_const, smul_eq_mul]
  have h2 : (Q.biUnion fun y =>
      ((Finset.univ : Finset (Torus d L)).filter (torusAdj y)).image (·, y)).card ≤
      Q.card * (2 * d) := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ y ∈ Q, (((Finset.univ : Finset (Torus d L)).filter (torusAdj y)).image (·, y)).card
        ≤ ∑ _y ∈ Q, 2 * d := Finset.sum_le_sum fun y _ =>
          Finset.card_image_le.trans (card_adj_le y)
      _ = Q.card * (2 * d) := by rw [Finset.sum_const, smul_eq_mul]
  have hcard : bdryCardTouching W Q ≤ 4 * d * Q.card := by
    unfold bdryCardTouching
    calc ((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
            p.1 ∉ W ∧ p.2 ∈ W ∧ torusAdj p.1 p.2 ∧ (p.1 ∈ Q ∨ p.2 ∈ Q)).card
        ≤ (Q.biUnion fun x => ((Finset.univ : Finset (Torus d L)).filter (torusAdj x)).image (x, ·)).card +
          (Q.biUnion fun y => ((Finset.univ : Finset (Torus d L)).filter (torusAdj y)).image (·, y)).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      _ ≤ Q.card * (2 * d) + Q.card * (2 * d) := Nat.add_le_add h1 h2
      _ = 4 * d * Q.card := by ring
  exact_mod_cast hcard

private theorem pow_mul_half_pow_le (d : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, ((n : ℝ) ^ d) * (1 / 2 : ℝ) ^ n ≤ A * (3 / 4 : ℝ) ^ n := by
  refine ⟨(3 : ℝ) ^ d * (d.factorial : ℝ), by positivity, fun n => ?_⟩
  have hfact : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have h1 := Real.pow_div_factorial_le_exp (x := (n : ℝ) / 3) (by positivity) d
  have h2 : ((n : ℝ) ^ d) ≤ (3 : ℝ) ^ d * (d.factorial : ℝ) * Real.exp ((n : ℝ) / 3) := by
    rw [div_pow, div_le_iff₀ hfact] at h1
    have h3 : (0 : ℝ) < (3 : ℝ) ^ d := by positivity
    rw [div_le_iff₀ h3] at h1
    linarith
  have hexp1 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    have hcube : Real.exp (1 / 3 : ℝ) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 := by
      rw [← Real.exp_nat_mul]
      have harg : (3 : ℕ) * (1 / 3 : ℝ) = 1 := by norm_num
      rw [harg]
      linarith [Real.exp_one_lt_d9]
    by_contra hlt
    push_neg at hlt
    have : (3 / 2 : ℝ) ^ 3 < Real.exp (1 / 3 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    linarith
  have hexpn : Real.exp ((n : ℝ) / 3) ≤ (3 / 2 : ℝ) ^ n := by
    have harg : (n : ℝ) / 3 = (n : ℕ) * (1 / 3 : ℝ) := by ring
    rw [harg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp1 n
  have h3 : ((n : ℝ) ^ d) ≤ (3 : ℝ) ^ d * (d.factorial : ℝ) * (3 / 2 : ℝ) ^ n :=
    h2.trans (mul_le_mul_of_nonneg_left hexpn (by positivity))
  have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n)
  calc ((n : ℝ) ^ d) * (1 / 2 : ℝ) ^ n
      ≤ (3 : ℝ) ^ d * (d.factorial : ℝ) * (3 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := h4
    _ = (3 : ℝ) ^ d * (d.factorial : ℝ) * (3 / 4 : ℝ) ^ n := by
        rw [mul_assoc, ← mul_pow]; norm_num

private theorem sum_weighted_pow_le (d : ℕ) :
    ∃ S : ℝ, 0 < S ∧ ∀ M : ℕ,
      ∑ r ∈ Finset.Icc 10 (M - 2), (1 / 2 : ℝ) ^ r * (((r + 2 : ℕ) : ℝ) ^ d) ≤ S := by
  obtain ⟨A, hA, hle⟩ := pow_mul_half_pow_le d
  refine ⟨16 * A, by positivity, fun M => ?_⟩
  have hterm : ∀ r : ℕ, (1 / 2 : ℝ) ^ r * (((r + 2 : ℕ) : ℝ) ^ d) ≤ 4 * A * (3 / 4 : ℝ) ^ r := by
    intro r
    have h := hle (r + 2)
    have e1 : (1 / 2 : ℝ) ^ (r + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ r := by ring
    have e2 : (3 / 4 : ℝ) ^ (r + 2) = (9 / 16 : ℝ) * (3 / 4 : ℝ) ^ r := by ring
    rw [e1, e2] at h
    have hpos : (0 : ℝ) ≤ A * (3 / 4 : ℝ) ^ r := by positivity
    linarith
  calc ∑ r ∈ Finset.Icc 10 (M - 2), (1 / 2 : ℝ) ^ r * (((r + 2 : ℕ) : ℝ) ^ d)
      ≤ ∑ r ∈ Finset.Icc 10 (M - 2), 4 * A * (3 / 4 : ℝ) ^ r :=
        Finset.sum_le_sum fun r _ => hterm r
    _ ≤ ∑ r ∈ Finset.range (M + 1), 4 * A * (3 / 4 : ℝ) ^ r :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun r hr => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hr).2; omega))
          (fun _ _ _ => by positivity)
    _ = 4 * A * ∑ r ∈ Finset.range (M + 1), (3 / 4 : ℝ) ^ r := by rw [← Finset.mul_sum]
    _ ≤ 4 * A * 4 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
        have hp : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (M + 1) := by positivity
        have heq : ((3 / 4 : ℝ) ^ (M + 1) - 1) / (3 / 4 - 1) = 4 - 4 * (3 / 4 : ℝ) ^ (M + 1) := by
          ring
        linarith
    _ = 16 * A := by ring

/-! ### Reading-algorithm upward closure and deep-block density bounds -/

private theorem blockSites_subset_of_mem_blockChildren {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hs0 : 0 < s) {B C : GridBlock d s k L} (hCB : C ∈ blockChildren B) :
    blockSites C ⊆ blockSites B := by
  unfold blockChildren at hCB
  split_ifs at hCB with hB
  · obtain ⟨-, hEq, hdiv_coord⟩ := Finset.mem_filter.mp hCB
    rcases C with ⟨jC, cC⟩
    dsimp only at hEq hdiv_coord
    subst hEq
    intro x hx
    unfold blockSites cubeSites at hx ⊢
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, fun i => ?_⟩
    have hℓ_dvd : levelSide s (B.1.val - 1 + 1) ∣ levelSide s (B.1.val + 1) := by
      have h1 : B.1.val - 1 + 1 = B.1.val := by omega
      rw [h1]
      exact levelSide_dvd_succ_reg s (by omega)
    have hmul : levelSide s (B.1.val + 1) =
        levelSide s (B.1.val - 1 + 1) *
          (levelSide s (B.1.val + 1) / levelSide s (B.1.val - 1 + 1)) :=
      (Nat.mul_div_cancel' hℓ_dvd).symm
    conv_lhs => rw [hmul]
    rw [← Nat.div_div_eq_div_mul, hx.2 i]
    exact hdiv_coord i
  · simp at hCB

private theorem mem_blockChildren_unique_parent {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    {C B₁ B₂ : GridBlock d s k L}
    (h1 : C ∈ blockChildren B₁) (h2 : C ∈ blockChildren B₂) : B₁ = B₂ := by
  unfold blockChildren at h1 h2
  split_ifs at h1 with hB1
  · split_ifs at h2 with hB2
    · obtain ⟨-, hEq1, hc1⟩ := Finset.mem_filter.mp h1
      obtain ⟨-, hEq2, hc2⟩ := Finset.mem_filter.mp h2
      have hlevel : B₁.1 = B₂.1 := by
        apply Fin.ext
        have e1 : C.1.val = B₁.1.val - 1 := congrArg Fin.val hEq1
        have e2 : C.1.val = B₂.1.val - 1 := congrArg Fin.val hEq2
        omega
      rcases B₁ with ⟨j1, b1⟩
      rcases B₂ with ⟨j2, b2⟩
      dsimp only at hlevel hB1 hB2 hEq1 hEq2 hc1 hc2
      subst hlevel
      congr 1
      funext i
      haveI : NeZero (L / levelSide s (j1.val + 1)) := hgrid j1
      apply ZMod.val_injective (L / levelSide s (j1.val + 1))
      rw [← hc1 i, ← hc2 i]
    · simp at h2
  · simp at h1

private theorem pickFirstBlock_mem {d s k L : ℕ} (cands : Finset (GridBlock d s k L))
    (h : cands.Nonempty) : pickFirstBlock cands h ∈ cands := by
  unfold pickFirstBlock
  exact (Finset.mem_image.mp (Finset.min'_mem _ _)).choose_spec.1

private theorem runReading_upward_closed {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk0 : 0 < k) (M : ℕ) (lbl : GridBlock d s k L → BlockLabel)
    {C P : GridBlock d s k L}
    (hC : C ∈ runReading (s := s) hk0 M lbl) (hCP : C ∈ blockChildren P) :
    P ∈ runReading (s := s) hk0 M lbl := by
  have step : ∀ n : ℕ, ∀ C P : GridBlock d s k L,
      C ∈ Nat.iterate (readingStep hk0 M lbl) n (initialRead hk0) →
      C ∈ blockChildren P →
      P ∈ Nat.iterate (readingStep hk0 M lbl) n (initialRead hk0) := by
    intro n
    induction n with
    | zero =>
        intro C P hC hCP
        simp only [Function.iterate_zero, id_eq, initialRead, Finset.mem_filter,
          Finset.mem_univ, true_and] at hC
        unfold blockChildren at hCP
        split_ifs at hCP with hP
        · obtain ⟨-, hEq, -⟩ := Finset.mem_filter.mp hCP
          have h1 : C.1.val = k - 1 := congrArg Fin.val hC
          have h2 : C.1.val = P.1.val - 1 := congrArg Fin.val hEq
          have h3 := P.1.isLt
          omega
        · simp at hCP
    | succ n ih =>
        intro C P hC hCP
        rw [Function.iterate_succ_apply'] at hC ⊢
        set rd := Nat.iterate (readingStep hk0 M lbl) n (initialRead hk0)
        unfold readingStep at hC ⊢
        dsimp only at hC ⊢
        split_ifs at hC ⊢ with h2 h3
        · rcases Finset.mem_union.mp hC with hC1 | hC2
          · exact Finset.mem_union_left _ (ih C P hC1 hCP)
          · have hpeq : P = pickFirstBlock _ h2 := mem_blockChildren_unique_parent hCP hC2
            rw [hpeq]
            exact Finset.mem_union_left _
              (@Finset.filter_subset _ _ (Classical.decPred _) rd _ (pickFirstBlock_mem _ h2))
        · rcases Finset.mem_union.mp hC with hC1 | hC2
          · exact Finset.mem_union_left _ (ih C P hC1 hCP)
          · have hpeq : P = pickFirstBlock _ h3 := mem_blockChildren_unique_parent hCP hC2
            rw [hpeq]
            exact Finset.mem_union_left _
              (@Finset.filter_subset _ _ (Classical.decPred _) rd _ (pickFirstBlock_mem _ h3))
        · exact ih C P hC hCP
  exact step _ C P hC hCP

private theorem exists_parent_block {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hs0 : 0 < s) (hdiv : levelSide s k ∣ L)
    (B' : GridBlock d s k L) (hlt : B'.1.val + 1 < k) :
    ∃ P : GridBlock d s k L, P.1.val = B'.1.val + 1 ∧ B' ∈ blockChildren P := by
  let jNext : Fin k := ⟨B'.1.val + 1, hlt⟩
  let ℓ₁ := levelSide s (B'.1.val + 1)
  let ℓ₂ := levelSide s (jNext.val + 1)
  let ratio := ℓ₂ / ℓ₁
  have hℓ₁_pos : 0 < ℓ₁ := levelSide_pos' hs0 _
  have hℓ₂_pos : 0 < ℓ₂ := levelSide_pos' hs0 _
  have hℓ₁_dvd_ℓ₂ : ℓ₁ ∣ ℓ₂ := levelSide_dvd_succ_reg s (by omega)
  have hℓ₂_dvd_L : ℓ₂ ∣ L := dvd_trans (levelSide_dvd_of_le_reg s (by omega) jNext.isLt) hdiv
  have hmul : ℓ₁ * ratio = ℓ₂ := Nat.mul_div_cancel' hℓ₁_dvd_ℓ₂
  have : NeZero (L / ℓ₁) := hgrid B'.1
  have : NeZero (L / ℓ₂) := hgrid jNext
  let cP : Torus d (L / ℓ₂) := fun i => (((B'.2 i).val / ratio : ℕ) : ZMod (L / ℓ₂))
  let P : GridBlock d s k L := ⟨jNext, cP⟩
  refine ⟨P, rfl, ?_⟩
  unfold blockChildren
  rw [dif_pos (show 0 < P.1.val by dsimp [P, jNext]; omega)]
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have hEq : B'.1 = ⟨P.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) P.1.isLt⟩ :=
    Fin.ext (by dsimp [P, jNext])
  refine ⟨hEq, fun i => ?_⟩
  have hdiv_lt : (B'.2 i).val / ratio < L / ℓ₂ := by
    refine Nat.div_lt_of_lt_mul ?_
    have hL_eq : L / ℓ₁ = ratio * (L / ℓ₂) := by
      have e1 : L = (L / ℓ₂) * ℓ₂ := (Nat.div_mul_cancel hℓ₂_dvd_L).symm
      have e2 : L = (ratio * (L / ℓ₂)) * ℓ₁ := by
        calc L = (L / ℓ₂) * ℓ₂ := e1
          _ = (L / ℓ₂) * (ℓ₁ * ratio) := by rw [hmul]
          _ = (ratio * (L / ℓ₂)) * ℓ₁ := by ring
      exact Nat.div_eq_of_eq_mul_left hℓ₁_pos e2
    rw [← hL_eq]
    exact ZMod.val_lt (B'.2 i)
  have hval : (P.2 i).val = (B'.2 i).val / ratio := by
    dsimp [P, cP]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
  have hcast : ((hEq ▸ B'.2) i).val = (B'.2 i).val := by
    cases B' with
    | mk jB cB =>
      dsimp only at hEq ⊢
  rw [hval, hcast]
  congr 1

private theorem block_eq_of_same_level_mem {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    {B₁ B₂ : GridBlock d s k L} (hlev : B₁.1 = B₂.1) {x : Torus d L}
    (h1 : x ∈ blockSites B₁) (h2 : x ∈ blockSites B₂) : B₁ = B₂ := by
  rcases B₁ with ⟨j1, b1⟩
  rcases B₂ with ⟨j2, b2⟩
  dsimp only at hlev
  subst hlev
  congr 1
  funext i
  have : NeZero (L / levelSide s (j1.val + 1)) := hgrid j1
  apply ZMod.val_injective (L / levelSide s (j1.val + 1))
  have e1 : (x i).val / levelSide s (j1.val + 1) = (b1 i).val := (Finset.mem_filter.mp h1).2 i
  have e2 : (x i).val / levelSide s (j1.val + 1) = (b2 i).val := (Finset.mem_filter.mp h2).2 i
  exact e1.symm.trans e2

private theorem no_read_descendant_of_deep {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hs0 : 0 < s) (hdiv : levelSide s k ∣ L)
    (hk0 : 0 < k) (M : ℕ) (lbl : GridBlock d s k L → BlockLabel)
    {B : GridBlock d s k L} (hdeep : isDeepBlock (runReading (s := s) hk0 M lbl) lbl B) :
    ∀ n : ℕ, ∀ B' : GridBlock d s k L,
      B.1.val - B'.1.val = n → B'.1.val < B.1.val →
      B' ∈ runReading (s := s) hk0 M lbl →
      Disjoint (blockSites B') (blockSites B) := by
  intro n
  induction n with
  | zero => intro B' hn hlt; omega
  | succ m ih =>
      intro B' hn hlt hB'
      rw [Finset.disjoint_left]
      intro x hx' hx
      obtain ⟨P, hPlev, hB'P⟩ := exists_parent_block hs0 hdiv B' (by omega)
      have hPin : P ∈ runReading (s := s) hk0 M lbl := runReading_upward_closed hk0 M lbl hB' hB'P
      have hxP : x ∈ blockSites P := blockSites_subset_of_mem_blockChildren hs0 hB'P hx'
      by_cases hPB : P.1.val = B.1.val
      · have hPeq : P = B := block_eq_of_same_level_mem (Fin.ext hPB) hxP hx
        rw [hPeq] at hB'P
        exact hdeep.2.2.2.1 B' hB'P hB'
      · have hPlt : P.1.val < B.1.val := by omega
        have hdisj := ih P (by omega) hPlt hPin
        exact Finset.disjoint_left.mp hdisj hxP hx

private theorem cubeSites_subset_blockSites_of_mem {d s k L : ℕ} [NeZero L]
    (hs0 : 0 < s) (q : Torus d (L / levelSide s 1)) (B : GridBlock d s k L)
    {x : Torus d L} (hxq : x ∈ cubeSites L (levelSide s 1) q) (hxB : x ∈ blockSites B) :
    cubeSites L (levelSide s 1) q ⊆ blockSites B := by
  have hdvd : levelSide s 1 ∣ levelSide s (B.1.val + 1) :=
    levelSide_dvd_of_le_reg s (le_refl 1) (by omega)
  obtain ⟨r, hr⟩ := hdvd
  intro y hy
  unfold blockSites at hxB ⊢
  unfold cubeSites at hxq hxB hy ⊢
  rw [Finset.mem_filter] at hxq hxB hy ⊢
  refine ⟨Finset.mem_univ _, fun i => ?_⟩
  conv_lhs => rw [hr]
  rw [← Nat.div_div_eq_div_mul, hy.2 i, ← hxq.2 i, Nat.div_div_eq_div_mul, ← hr]
  exact hxB.2 i

private theorem sum_cubes_in_block {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hs0 : 0 < s) (hdiv : levelSide s k ∣ L)
    (hk0 : 0 < k) (B : GridBlock d s k L) (S : Finset (Torus d L)) :
    letI : NeZero (L / s) := hgrid ⟨0, hk0⟩
    ∑ q ∈ Finset.univ.filter (fun q : Torus d (L / s) => cubeSites L s q ⊆ blockSites B),
        ((S ∩ cubeSites L s q).card : ℝ) = ((S ∩ blockSites B).card : ℝ) := by
  have : NeZero (L / s) := hgrid ⟨0, hk0⟩
  have hs_dvd : s ∣ L := dvd_trans (levelSide_dvd_of_le_reg s (le_refl 1) hk0) hdiv
  rw [sum_card_cubes_eq hs_dvd]
  have h1 : ∀ x ∈ S, (if gridCube s x ∈ Finset.univ.filter
      (fun q : Torus d (L / s) => cubeSites L s q ⊆ blockSites B) then (1 : ℝ) else 0) =
      if x ∈ blockSites B then 1 else 0 := by
    intro x _
    have hiff : gridCube s x ∈ Finset.univ.filter
        (fun q : Torus d (L / s) => cubeSites L s q ⊆ blockSites B) ↔ x ∈ blockSites B := by
      rw [Finset.mem_filter]
      constructor
      · intro h
        exact h.2 ((mem_cubeSites_iff_reg hs_dvd x (gridCube s x)).mpr rfl)
      · intro hxB
        exact ⟨Finset.mem_univ _,
          cubeSites_subset_blockSites_of_mem hs0 (gridCube s x) B
            ((mem_cubeSites_iff_reg hs_dvd x (gridCube s x)).mpr rfl) hxB⟩
    simp only [hiff]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilt : S.filter (fun x => x ∈ blockSites B) = S ∩ blockSites B := by
    ext x; simp only [Finset.mem_filter, Finset.mem_inter]
  rw [hfilt]

private theorem mem_innerCubes_self {d m : ℕ} [NeZero m] {O : Finset (Torus d m)} {q : Torus d m}
    (h : q ∈ innerCubes O) : q ∈ O :=
  (Finset.mem_filter.mp h).2 q (linf_self q 2)

private theorem leaf_density_bounds {d s k L M : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hM : 20 ≤ M) (hMs : M + 2 ≤ s) (hdiv : levelSide s k ∣ L) (hL : 3 * levelSide s k ≤ L)
    (b : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1 / 16)
    (hk0 : 0 < k) (W : Finset (Torus d L)) (r : ℕ) (hr4 : 4 ≤ r) (hrM : r + 2 ≤ M) :
    letI : NeZero (L / s) := hgrid ⟨0, hk0⟩
    let lam := leafOf hk0 M b W
    let kind : Torus d (L / s) → BlockLabel := leafCubeKind hk0 lam
    (∀ q ∈ boundaryCubes (farCubes kind .e r),
      ((W ∩ cubeSites L s q).card : ℝ) ≤ b * ((cubeSites (d := d) L s q).card : ℝ)) ∧
    (∀ q ∈ boundaryCubes (farCubes kind .h r),
      (((Finset.univ \ W) ∩ cubeSites L s q).card : ℝ) ≤
        b * ((cubeSites (d := d) L s q).card : ℝ)) ∧
    (∑ q ∈ innerCubes (farCubes kind .e r), ((W ∩ cubeSites L s q).card : ℝ) ≤
      2 * b * ∑ q ∈ innerCubes (farCubes kind .e r), ((cubeSites (d := d) L s q).card : ℝ)) ∧
    (∑ q ∈ innerCubes (farCubes kind .h r), (((Finset.univ \ W) ∩ cubeSites L s q).card : ℝ) ≤
      2 * b * ∑ q ∈ innerCubes (farCubes kind .h r), ((cubeSites (d := d) L s q).card : ℝ)) := by
  classical
  have : NeZero (L / s) := hgrid ⟨0, hk0⟩
  have : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
  have hs0 : 0 < s := by omega
  have hs_dvd : s ∣ L := dvd_trans (levelSide_dvd_of_le_reg s (le_refl 1) hk0) hdiv
  set lam := leafOf (s := s) hk0 M b W
  set kind : Torus d (L / s) → BlockLabel := leafCubeKind hk0 lam
  set lbl := blockLabelOf b W
  set rd := runReading (s := s) hk0 M lbl
  have hlam_rd : lam.read = rd := rfl
  have hlam_lbl : ∀ B ∈ rd, (lam.label B).getD .n = lbl B := by
    intro B hB
    dsimp only [lam, leafOf]
    rw [if_pos hB]
    rfl
  have hinv := @leaf_termination_invariants d s k L hd hk _ hgrid M hM hMs hdiv hL b hb0 hb1 W
  have hdeep_iff : ∀ B : GridBlock d s k L,
      isDeepBlock lam.read (fun B' => (lam.label B').getD .n) B ↔ isDeepBlock rd lbl B := by
    intro B
    unfold isDeepBlock
    rw [hlam_rd]
    dsimp only
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      rw [hlam_lbl B h2] at h3
      refine ⟨h1, h2, h3, h4, fun c' hc' hmem => ?_⟩
      have := h5 c' hc' hmem
      rwa [hlam_lbl _ hmem, hlam_lbl B h2] at this
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, by rwa [hlam_lbl B h2], h4, fun c' hc' hmem => ?_⟩
      rw [hlam_lbl _ hmem, hlam_lbl B h2]
      exact h5 c' hc' hmem
  have hcube_pos : ∀ q : Torus d (L / s), (0 : ℝ) < ((cubeSites (d := d) L s q).card : ℝ) := by
    intro q
    have h1 : s ^ d ≤ (cubeSites L s q).card := pow_le_card_cubeSites hs_dvd hs0 q
    have h2 : 0 < s ^ d := Nat.pow_pos hs0
    exact_mod_cast lt_of_lt_of_le h2 h1
  have hread_e : ∀ q : Torus d (L / s), (⟨⟨0, hk0⟩, q⟩ : GridBlock d s k L) ∈ lam.read →
      kind q = .e → ((W ∩ cubeSites L s q).card : ℝ) ≤ b * ((cubeSites (d := d) L s q).card : ℝ) := by
    intro q hmem hkq
    have h1 : lbl ⟨⟨0, hk0⟩, q⟩ = .e := by
      have hk : kind q = (lam.label ⟨⟨0, hk0⟩, q⟩).getD .n := by
        dsimp only [kind, leafCubeKind, cubeKindOf]
        rw [if_pos hmem]
      rw [hk, hlam_lbl _ hmem] at hkq
      exact hkq
    dsimp only [lbl, blockLabelOf] at h1
    rw [levelThresh_one] at h1
    by_contra hgt
    push_neg at hgt
    have hdiv_gt : ¬ ((W ∩ blockSites (⟨⟨0, hk0⟩, q⟩ : GridBlock d s k L)).card : ℝ) /
        ((blockSites (⟨⟨0, hk0⟩, q⟩ : GridBlock d s k L)).card : ℝ) ≤ b := by
      rw [not_le]
      exact (lt_div_iff₀ (hcube_pos q)).mpr hgt
    rw [if_neg hdiv_gt] at h1
    split_ifs at h1
  have hread_h : ∀ q : Torus d (L / s), (⟨⟨0, hk0⟩, q⟩ : GridBlock d s k L) ∈ lam.read →
      kind q = .h →
      (((Finset.univ \ W) ∩ cubeSites L s q).card : ℝ) ≤
        b * ((cubeSites (d := d) L s q).card : ℝ) := by
    intro q hmem hkq
    have h1 : lbl ⟨⟨0, hk0⟩, q⟩ = .h := by
      have hk : kind q = (lam.label ⟨⟨0, hk0⟩, q⟩).getD .n := by
        dsimp only [kind, leafCubeKind, cubeKindOf]
        rw [if_pos hmem]
      rw [hk, hlam_lbl _ hmem] at hkq
      exact hkq
    dsimp only [lbl, blockLabelOf] at h1
    rw [levelThresh_one] at h1
    have hge : 1 - b ≤ ((W ∩ cubeSites L s q).card : ℝ) / ((cubeSites (d := d) L s q).card : ℝ) := by
      split_ifs at h1 with hle hge
      exact hge
    have hmul : (1 - b) * ((cubeSites (d := d) L s q).card : ℝ) ≤ ((W ∩ cubeSites L s q).card : ℝ) :=
      (le_div_iff₀ (hcube_pos q)).mp hge
    have hpart : ((Finset.univ \ W) ∩ cubeSites L s q).card + (W ∩ cubeSites L s q).card =
        (cubeSites L s q).card := by
      have heq : (Finset.univ \ W) ∩ cubeSites L s q = cubeSites L s q \ W := by
        ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]; exact and_comm
      rw [heq, Finset.inter_comm]
      exact Finset.card_sdiff_add_card_inter (cubeSites L s q) W
    have hpartR : (((Finset.univ \ W) ∩ cubeSites L s q).card : ℝ) +
        ((W ∩ cubeSites L s q).card : ℝ) = ((cubeSites (d := d) L s q).card : ℝ) := by
      exact_mod_cast hpart
    linarith
  have hbd_e : ∀ q ∈ boundaryCubes (farCubes kind .e r),
      ((W ∩ cubeSites L s q).card : ℝ) ≤ b * ((cubeSites (d := d) L s q).card : ℝ) := by
    intro q hq
    obtain ⟨hkq, hdq⟩ := boundary_far hr4 hq
    have hmem := hinv.1 q (hdq.trans (WithTop.coe_le_coe.mpr hrM))
    exact hread_e q hmem hkq
  have hbd_h : ∀ q ∈ boundaryCubes (farCubes kind .h r),
      (((Finset.univ \ W) ∩ cubeSites L s q).card : ℝ) ≤
        b * ((cubeSites (d := d) L s q).card : ℝ) := by
    intro q hq
    obtain ⟨hkq, hdq⟩ := boundary_far hr4 hq
    have hmem := hinv.1 q (hdq.trans (WithTop.coe_le_coe.mpr hrM))
    exact hread_h q hmem hkq
  have hdeep_disj : ∀ B₁ B₂ : GridBlock d s k L,
      isDeepBlock lam.read (fun B' => (lam.label B').getD .n) B₁ →
      isDeepBlock lam.read (fun B' => (lam.label B').getD .n) B₂ →
      B₁ ≠ B₂ → Disjoint (blockSites B₁) (blockSites B₂) := by
    intro B₁ B₂ h1 h2 hne
    rcases lt_trichotomy B₁.1.val B₂.1.val with hlt | heq | hgt
    · exact no_read_descendant_of_deep hs0 hdiv hk0 M lbl ((hdeep_iff B₂).mp h2) _ B₁ rfl hlt h1.2.1
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne (block_eq_of_same_level_mem (Fin.ext heq) hx1 hx2)
    · exact (no_read_descendant_of_deep hs0 hdiv hk0 M lbl ((hdeep_iff B₁).mp h1) _ B₂ rfl hgt h2.2.1).symm
  have hdeep_cube_not_read : ∀ B : GridBlock d s k L,
      isDeepBlock lam.read (fun B' => (lam.label B').getD .n) B →
      ∀ q : Torus d (L / s), cubeSites L s q ⊆ blockSites B →
      (⟨⟨0, hk0⟩, q⟩ : GridBlock d s k L) ∉ lam.read := by
    intro B hB q hsub hmem
    have hdisj := no_read_descendant_of_deep hs0 hdiv hk0 M lbl ((hdeep_iff B).mp hB) _
      ⟨⟨0, hk0⟩, q⟩ rfl hB.1 hmem
    have hne : (cubeSites L s q).Nonempty := Finset.card_pos.mp
      (lt_of_lt_of_le (Nat.pow_pos hs0) (pow_le_card_cubeSites hs_dvd hs0 q))
    obtain ⟨x, hx⟩ := hne
    exact Finset.disjoint_left.mp hdisj hx (hsub hx)
  have hdeep_cube_kind : ∀ B : GridBlock d s k L,
      isDeepBlock lam.read (fun B' => (lam.label B').getD .n) B →
      ∀ q : Torus d (L / s), cubeSites L s q ⊆ blockSites B →
      kind q = (lam.label B).getD .n := by
    intro B hB q hsub
    have hnr := hdeep_cube_not_read B hB q hsub
    dsimp only [kind, leafCubeKind, cubeKindOf]
    rw [if_neg hnr]
    split_ifs with hanc
    · have hch := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (Classical.choose_spec hanc)
      have hne : (cubeSites L s q).Nonempty := Finset.card_pos.mp
        (lt_of_lt_of_le (Nat.pow_pos hs0) (pow_le_card_cubeSites hs_dvd hs0 q))
      obtain ⟨x, hx⟩ := hne
      have heq : Classical.choose hanc = B := by
        by_contra hneq
        exact Finset.disjoint_left.mp (hdeep_disj _ B hch.2.1 hB hneq) (hch.2.2 hx) (hsub hx)
      rw [heq]
    · exfalso
      exact hanc ⟨B, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hB.2.1, hB, hsub⟩⟩
  have hdeep_cube_inner : ∀ ℓ : BlockLabel, ∀ B : GridBlock d s k L,
      isDeepBlock lam.read (fun B' => (lam.label B').getD .n) B →
      lam.label B = some ℓ →
      ∀ q : Torus d (L / s), cubeSites L s q ⊆ blockSites B →
      q ∈ innerCubes (farCubes kind ℓ r) := by
    intro ℓ B hB hBlbl q hsub
    have hnr := hdeep_cube_not_read B hB q hsub
    have hfarM : ¬ contourDist kind q ≤ (M : WithTop ℕ) := fun hdM => hnr (hinv.1 q hdM)
    have hkq : kind q = ℓ := by rw [hdeep_cube_kind B hB q hsub, hBlbl]; rfl
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q' hqq' => ?_⟩
    refine (mem_farCubes kind ℓ r q').mpr ⟨?_, ?_⟩
    · rw [← hkq]
      exact kind_const kind 2 hqq' (not_contourDist_mono (by omega) hfarM)
    · intro hdq'
      have := contourDist_near kind hqq' hdq'
      exact hfarM (this.trans (WithTop.coe_le_coe.mpr (show 2 + r ≤ M by omega)))
  have hinner_gen : ∀ (ℓ : BlockLabel) (S : Finset (Torus d L)),
      ℓ ≠ .n →
      (∀ q : Torus d (L / s), (⟨⟨0, hk0⟩, q⟩ : GridBlock d s k L) ∈ lam.read → kind q = ℓ →
        ((S ∩ cubeSites L s q).card : ℝ) ≤ b * ((cubeSites (d := d) L s q).card : ℝ)) →
      (∀ B : GridBlock d s k L,
        isDeepBlock lam.read (fun B' => (lam.label B').getD .n) B →
        lam.label B = some ℓ →
        ((S ∩ blockSites B).card : ℝ) ≤ 2 * b * ((blockSites B).card : ℝ)) →
      ∑ q ∈ innerCubes (farCubes kind ℓ r), ((S ∩ cubeSites L s q).card : ℝ) ≤
        2 * b * ∑ q ∈ innerCubes (farCubes kind ℓ r), ((cubeSites (d := d) L s q).card : ℝ) := by
    intro ℓ S hℓn hread_bd hdeep_bd
    set I : Finset (Torus d (L / s)) := innerCubes (farCubes kind ℓ r)
    set Iread : Finset (Torus d (L / s)) :=
      I.filter fun q : Torus d (L / s) => (⟨⟨0, hk0⟩, q⟩ : GridBlock d s k L) ∈ lam.read
    set Iun : Finset (Torus d (L / s)) :=
      I.filter fun q : Torus d (L / s) => (⟨⟨0, hk0⟩, q⟩ : GridBlock d s k L) ∉ lam.read
    set D := lam.read.filter fun B =>
      isDeepBlock lam.read (fun B' => (lam.label B').getD .n) B ∧ lam.label B = some ℓ
    have hI_split : ∀ g : Torus d (L / s) → ℝ,
        ∑ q ∈ I, g q = ∑ q ∈ Iread, g q + ∑ q ∈ Iun, g q := by
      intro g
      exact (Finset.sum_filter_add_sum_filter_not I
        (fun q : Torus d (L / s) => (⟨⟨0, hk0⟩, q⟩ : GridBlock d s k L) ∈ lam.read) g).symm
    have hread_sum : ∑ q ∈ Iread, ((S ∩ cubeSites L s q).card : ℝ) ≤
        2 * b * ∑ q ∈ Iread, ((cubeSites (d := d) L s q).card : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      obtain ⟨hqI, hqr⟩ := Finset.mem_filter.mp hq
      have hqO : q ∈ farCubes kind ℓ r := mem_innerCubes_self hqI
      have hkq : kind q = ℓ := ((mem_farCubes kind ℓ r q).mp hqO).1
      have h1 := hread_bd q hqr hkq
      have h2 : 0 ≤ b * ((cubeSites (d := d) L s q).card : ℝ) := by positivity
      linarith
    have hIun_eq : Iun = D.biUnion fun B =>
        Finset.univ.filter (fun q : Torus d (L / s) => cubeSites L s q ⊆ blockSites B) := by
      ext q
      rw [Finset.mem_biUnion]
      constructor
      · intro hq
        obtain ⟨hqI, hqnr⟩ := Finset.mem_filter.mp hq
        have hqO : q ∈ farCubes kind ℓ r := mem_innerCubes_self hqI
        have hkq : kind q = ℓ := ((mem_farCubes kind ℓ r q).mp hqO).1
        dsimp only [kind, leafCubeKind, cubeKindOf] at hkq
        rw [if_neg hqnr] at hkq
        split_ifs at hkq with hanc
        · set B := Classical.choose hanc
          have hB := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (Classical.choose_spec hanc)
          have hBlbl : lam.label B = some ℓ := by
            have hB1 : B ∈ runReading (s := s) hk0 M (blockLabelOf b W) := hB.1
            have hsome : lam.label B = some (lbl B) := by
              dsimp only [lam, leafOf]; rw [if_pos hB1]
            rw [hsome] at hkq ⊢
            simpa using hkq
          exact ⟨B, Finset.mem_filter.mpr ⟨hB.1, hB.2.1, hBlbl⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB.2.2⟩⟩
        · exact absurd hkq.symm hℓn
      · rintro ⟨B, hBD, hqB⟩
        obtain ⟨_, hBdeep, hBlbl⟩ := Finset.mem_filter.mp hBD
        have hsub : cubeSites L s q ⊆ blockSites B := (Finset.mem_filter.mp hqB).2
        exact Finset.mem_filter.mpr ⟨hdeep_cube_inner ℓ B hBdeep hBlbl q hsub,
          hdeep_cube_not_read B hBdeep q hsub⟩
    have hD_pw : Set.PairwiseDisjoint (↑D : Set (GridBlock d s k L))
        (fun B => Finset.univ.filter (fun q : Torus d (L / s) => cubeSites L s q ⊆ blockSites B)) := by
      intro B₁ hB₁ B₂ hB₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      have hne_q : (cubeSites L s q).Nonempty := Finset.card_pos.mp
        (lt_of_lt_of_le (Nat.pow_pos hs0) (pow_le_card_cubeSites hs_dvd hs0 q))
      obtain ⟨x, hx⟩ := hne_q
      exact Finset.disjoint_left.mp
        (hdeep_disj B₁ B₂ (Finset.mem_filter.mp hB₁).2.1 (Finset.mem_filter.mp hB₂).2.1 hne)
        ((Finset.mem_filter.mp hq1).2 hx) ((Finset.mem_filter.mp hq2).2 hx)
    have hun_sum : ∑ q ∈ Iun, ((S ∩ cubeSites L s q).card : ℝ) ≤
        2 * b * ∑ q ∈ Iun, ((cubeSites (d := d) L s q).card : ℝ) := by
      rw [hIun_eq, Finset.sum_biUnion hD_pw, Finset.sum_biUnion hD_pw, Finset.mul_sum]
      refine Finset.sum_le_sum fun B hB => ?_
      rw [sum_cubes_in_block hs0 hdiv hk0 B S]
      have hU := sum_cubes_in_block hs0 hdiv hk0 B (Finset.univ : Finset (Torus d L))
      simp only [Finset.univ_inter] at hU
      rw [hU]
      exact hdeep_bd B (Finset.mem_filter.mp hB).2.1 (Finset.mem_filter.mp hB).2.2
    rw [hI_split, hI_split, mul_add]
    exact add_le_add hread_sum hun_sum
  refine ⟨hbd_e, hbd_h, ?_, ?_⟩
  · refine hinner_gen .e W (by decide) hread_e fun B hB hBlbl => ?_
    rcases hinv.2.1 B hB with ⟨_, hle⟩ | ⟨hcon, _⟩
    · exact hle
    · rw [hBlbl] at hcon; cases hcon
  · refine hinner_gen .h (Finset.univ \ W) (by decide) hread_h fun B hB hBlbl => ?_
    rcases hinv.2.1 B hB with ⟨hcon, _⟩ | ⟨_, hle⟩
    · rw [hBlbl] at hcon; cases hcon
    · have hset : (Finset.univ \ W) ∩ blockSites B = blockSites B \ W := by
        ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]; exact and_comm
      rw [hset]
      exact hle

/-! ### Fixed-`r` shift selection and geometric `r`-averaging for `leaf_region_choice` -/

private theorem farCubes_shift_ne_univ {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hs0 : 0 < s) (hdiv : levelSide s k ∣ L) (hk0 : 0 < k) (lam : Leaf d s k L)
    (hpay : 1 ≤ payCount hk0 lam) (ℓ : BlockLabel) (r : ℕ) (τ : Torus d L) :
    letI : NeZero (L / s) := hgrid ⟨0, hk0⟩
    let kind : Torus d (L / s) → BlockLabel := leafCubeKind hk0 lam
    (unionCubes L s (farCubes kind ℓ r)).image (· + τ) ≠ Finset.univ := by
  have : NeZero (L / s) := hgrid ⟨0, hk0⟩
  have : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
  have hs_dvd : s ∣ L := dvd_trans (levelSide_dvd_of_le_reg s (le_refl 1) hk0) hdiv
  set kind : Torus d (L / s) → BlockLabel := leafCubeKind hk0 lam
  have hCne : (contourCubes kind).Nonempty := by
    have hpay' : 1 ≤ (Finset.univ.filter fun q : Torus d (L / s) => kind q = .n).card +
        ((Finset.univ.product Finset.univ).filter fun p : Torus d (L / s) × Torus d (L / s) =>
          gridNeighbor p.1 p.2 ∧ kind p.1 = .e ∧ kind p.2 = .h).card := hpay
    by_cases h1 : 0 < (Finset.univ.filter fun q : Torus d (L / s) => kind q = .n).card
    · obtain ⟨q, hq⟩ := Finset.card_pos.mp h1
      exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp hq).2⟩⟩
    · have h2 : 0 < ((Finset.univ.product Finset.univ).filter fun p :
          Torus d (L / s) × Torus d (L / s) =>
          gridNeighbor p.1 p.2 ∧ kind p.1 = .e ∧ kind p.2 = .h).card := by omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp h2
      obtain ⟨-, hnb, hpe, hph⟩ := Finset.mem_filter.mp hp
      exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨hpe, p.2, hnb, hph⟩)⟩⟩
  obtain ⟨q₀, hq₀⟩ := hCne
  have hne_q : (cubeSites L s q₀).Nonempty := Finset.card_pos.mp
    (lt_of_lt_of_le (Nat.pow_pos hs0) (pow_le_card_cubeSites hs_dvd hs0 q₀))
  obtain ⟨y, hy⟩ := hne_q
  dsimp only
  intro huniv
  have hmem : y + τ ∈ (unionCubes L s (farCubes kind ℓ r)).image (· + τ) := by
    rw [huniv]; exact Finset.mem_univ _
  rw [mem_shift_iff, add_sub_cancel_right, mem_unionCubes_iff hs_dvd,
    (mem_cubeSites_iff_reg hs_dvd y q₀).mp hy] at hmem
  have hdist0 : contourDist kind q₀ ≤ (r : WithTop ℕ) :=
    (contourDist_le_iff kind q₀ r).mpr ⟨q₀, hq₀, linf_self q₀ r⟩
  exact ((mem_farCubes kind ℓ r q₀).mp hmem).2 hdist0

private theorem rest_vol_bound {d s k L w M r : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hd : 2 ≤ d) (hw : 1 ≤ w) (hws : 8 * w ≤ s) (hr10 : 10 ≤ r) (hrM : r + 2 ≤ M)
    (hdiv : levelSide s k ∣ L) (hk0 : 0 < k) (lam : Leaf d s k L) (hpay : 1 ≤ payCount hk0 lam)
    {C51 η T : ℝ} (hC51 : 0 < C51) (hη0 : 0 < η) (hT0 : 0 < T) (hTle : T ≤ η / 8)
    (hcnt : letI : NeZero (L / s) := hgrid ⟨0, hk0⟩
      let kind : Torus d (L / s) → BlockLabel := leafCubeKind hk0 lam
      ((Finset.univ.filter fun q : Torus d (L / s) =>
        contourDist kind q ≤ (M : WithTop ℕ)).card : ℝ) ≤
        C51 * ((M : ℝ) ^ d) * (payCount hk0 lam : ℝ))
    {τ τ' : Torus d L} (hτ : τ ∈ shiftVectors d L s) (hτ' : τ' ∈ shiftVectors d L s) :
    letI : NeZero (L / s) := hgrid ⟨0, hk0⟩
    let kind : Torus d (L / s) → BlockLabel := leafCubeKind hk0 lam
    let Oe_s := unionCubes L s (farCubes kind .e r)
    let Oh_s := unionCubes L s (farCubes kind .h r)
    let φ := gasPhi Oe_s w τ
    let A := Oh_s.image (· + τ')
    let ψ := restCut (Oe_s.image (· + τ)) A w
    (η + T * Real.log 2) * (∑ x : Torus d L, ψ x ^ 2 + ((restSites φ A).card : ℝ)) ≤
      4 * C51 * ((2 ^ d : ℕ) : ℝ) * ((M : ℝ) ^ d) * (s : ℝ) * η *
        ((s ^ (d - 1) : ℕ) : ℝ) * (payCount hk0 lam : ℝ) := by
  have : NeZero (L / s) := hgrid ⟨0, hk0⟩
  have hs0 : 0 < s := by omega
  have hs_dvd : s ∣ L := dvd_trans (levelSide_dvd_of_le_reg s (le_refl 1) hk0) hdiv
  set kind : Torus d (L / s) → BlockLabel := leafCubeKind hk0 lam
  set Oe := farCubes kind .e r
  set Oh := farCubes kind .h r
  set Oe_s := unionCubes L s Oe
  set Oh_s := unionCubes L s Oh
  set Ae := Oe_s.image (· + τ)
  set A := Oh_s.image (· + τ')
  set φ := gasPhi Oe_s w τ
  set ψ := restCut Ae A w
  have hφ_sin : ∀ x, φ x = Real.sin (gasAngle Ae w x) := fun x => gasPhi_eq_sin Oe_s w τ x
  have hrest_supp : ∀ x : Torus d L,
      ¬ contourDist kind (gridCube s x) ≤ (M : WithTop ℕ) → ψ x = 0 ∧ x ∉ restSites φ A := by
    intro x hfar
    have hfar_r2 : ¬ contourDist kind (gridCube s x) ≤ ((r + 2 : ℕ) : WithTop ℕ) :=
      not_contourDist_mono hrM hfar
    have hnotC : gridCube s x ∉ contourCubes kind := fun hc =>
      hfar ((contourDist_le_iff kind _ M).mpr ⟨_, hc, linf_self _ M⟩)
    have hne_n : kind (gridCube s x) ≠ .n := fun hn =>
      hnotC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hn⟩)
    cases hkx : kind (gridCube s x) with
    | n => exact absurd hkx hne_n
    | e =>
        have hin : gridCube s x ∈ innerCubes Oe := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q' hq' => (mem_farCubes kind .e r q').mpr ⟨?_, ?_⟩⟩
          · rw [← hkx]; exact kind_const kind 2 hq' (not_contourDist_mono (by omega) hfar)
          · intro hdr
            exact hfar_r2 ((contourDist_near kind hq' hdr).trans
              (WithTop.coe_le_coe.mpr (show 2 + r ≤ r + 2 by omega)))
        have hne : Ae ≠ Finset.univ := farCubes_shift_ne_univ hs0 hdiv hk0 lam hpay .e r τ
        have hdeep := deep_of_inner hs_dvd hs0 (show 2 * w ≤ s by omega) Oe hτ hin hne
        change 2 * w < distToComp Ae x at hdeep
        have hnl : ¬ inLayer Ae (2 * w) x := fun h => by have := h.2.2; omega
        have hang : gasAngle Ae w x = Real.pi / 2 := by
          rcases gasAngle_of_not_layer hw Ae x hnl with ⟨_, hnx⟩ | hang
          · exact absurd ((distToComp_pos_iff hne x).mp (by omega)) hnx
          · exact hang
        constructor
        · dsimp only [ψ, restCut]; split_ifs
          · rfl
          · rw [hang, Real.cos_pi_div_two]
        · intro hmem
          have hφ1 : φ x = 1 := by rw [hφ_sin x, hang, Real.sin_pi_div_two]
          have h1 := (Finset.mem_sdiff.mp hmem).2
          exact h1 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩))
    | h =>
        have hin : gridCube s x ∈ innerCubes Oh := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q' hq' => (mem_farCubes kind .h r q').mpr ⟨?_, ?_⟩⟩
          · rw [← hkx]; exact kind_const kind 2 hq' (not_contourDist_mono (by omega) hfar)
          · intro hdr
            exact hfar_r2 ((contourDist_near kind hq' hdr).trans
              (WithTop.coe_le_coe.mpr (show 2 + r ≤ r + 2 by omega)))
        have hne : A ≠ Finset.univ := farCubes_shift_ne_univ hs0 hdiv hk0 lam hpay .h r τ'
        have hdeep := deep_of_inner hs_dvd hs0 (show 2 ≤ s by omega) Oh hτ' hin hne
        change 2 < distToComp A x at hdeep
        have hxI : x ∈ heavyInterior A := by
          unfold heavyInterior; rw [if_neg hne, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by omega⟩
        constructor
        · dsimp only [ψ, restCut]; rw [if_pos hxI]
        · intro hmem
          exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_right _ (heavyInterior_subset A hxI))
  set JM := Finset.univ.filter fun q : Torus d (L / s) => contourDist kind q ≤ (M : WithTop ℕ)
  have hJM_sites : ∑ x : Torus d L, (if gridCube s x ∈ JM then (1 : ℝ) else 0) ≤
      C51 * ((M : ℝ) ^ d) * (payCount hk0 lam : ℝ) * (((2 * s) ^ d : ℕ) : ℝ) := by
    have h1 := sum_over_cubes_le hs_dvd hs0 JM (Finset.univ : Finset (Torus d L)) zero_le_one
      (fun q _ => by rw [Finset.univ_inter, one_mul])
    rw [one_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hcnt (Nat.cast_nonneg _))
  have hrest_vol : ∑ x : Torus d L, ψ x ^ 2 + ((restSites φ A).card : ℝ) ≤
      2 * (C51 * ((M : ℝ) ^ d) * (payCount hk0 lam : ℝ) * (((2 * s) ^ d : ℕ) : ℝ)) := by
    have h1 : ∑ x : Torus d L, ψ x ^ 2 ≤ ∑ x : Torus d L, if gridCube s x ∈ JM then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : gridCube s x ∈ JM
      · rw [if_pos hx]
        have hψ : ψ x ∈ Set.Icc (0 : ℝ) 1 := restCut_mem Ae A w x
        nlinarith [hψ.1, hψ.2]
      · rw [if_neg hx]
        have hfar : ¬ contourDist kind (gridCube s x) ≤ (M : WithTop ℕ) := fun h =>
          hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [(hrest_supp x hfar).1]; norm_num
    have h2 : ((restSites φ A).card : ℝ) ≤ ∑ x : Torus d L, if gridCube s x ∈ JM then (1 : ℝ) else 0 := by
      have hcard : ((restSites φ A).card : ℝ) = ∑ x : Torus d L, if x ∈ restSites φ A then (1 : ℝ) else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcard]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : gridCube s x ∈ JM
      · rw [if_pos hx]; split_ifs <;> norm_num
      · rw [if_neg hx]
        have hfar : ¬ contourDist kind (gridCube s x) ≤ (M : WithTop ℕ) := fun h =>
          hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [if_neg (hrest_supp x hfar).2]
    linarith
  have hηT : η + T * Real.log 2 ≤ 2 * η := by
    have hlog1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  have h2sd : (((2 * s) ^ d : ℕ) : ℝ) = ((2 ^ d : ℕ) : ℝ) * (((s ^ (d - 1) : ℕ) : ℝ) * (s : ℝ)) := by
    have e : s ^ d = s ^ (d - 1) * s := by rw [← pow_succ]; congr 1; omega
    rw [mul_pow, Nat.cast_mul, e, Nat.cast_mul]
  have hvol_nn : 0 ≤ ∑ x : Torus d L, ψ x ^ 2 + ((restSites φ A).card : ℝ) :=
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have h1 := mul_le_mul hηT hrest_vol hvol_nn (by linarith)
  refine h1.trans (le_of_eq ?_)
  rw [h2sd]; ring

private theorem fixed_r_region_choice {d : ℕ} (hd : 2 ≤ d)
    {C41 C42 C51 Mp c : ℝ} (hC41 : 0 < C41) (hC42 : 0 < C42) (hC51 : 0 < C51)
    (hMp : 0 ≤ Mp) (hc : 0 < c)
    {b η T : ℝ} {w M s k L : ℕ} (hk : 2 ≤ k) (hk0 : 0 < k)
    [NeZero L] [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hb0 : 0 < b) (hb1 : b ≤ 1 / 16) (hw : 1 ≤ w) (hM : 20 ≤ M) (hMs : M + 2 ≤ s)
    (hws : 8 * w ≤ s) (hη0 : 0 < η) (hT0 : 0 < T) (hTle : T ≤ η / 8)
    (hdiv : levelSide s k ∣ L) (hL3 : 3 * levelSide s k ≤ L)
    (μ μL : ℝ) (hμp : |freePressureZero d μ| ≤ Mp)
    (U : Repulsion) (hcoex : phiE d L U T μ μL b s = phiH d L U T μ μL b s)
    (lam : Leaf d s k L) (f : State d L U) (hpay : 1 ≤ payCount hk0 lam)
    (hf : ∀ W : Finset (Torus d L), 0 < f.heavyLaw W → leafOf hk0 M b W = lam)
    (Z : Finset (Torus d L))
    (hZ : ∀ x ∈ Z, ∃ q : Torus d (L / levelSide s 1),
      x ∈ cubeSites L (levelSide s 1) q ∧
      @contourDist d (L / levelSide s 1) (hgrid ⟨0, hk0⟩)
        (leafCubeKind hk0 lam) q ≤ ((1 : ℕ) : WithTop ℕ))
    (errL : ℝ)
    (h41 : letI : NeZero (L / s) := hgrid ⟨0, hk0⟩
      ∀ (Ocubes : Finset (Torus d (L / s))),
        let O := unionCubes L s Ocubes
        let QO := boundaryCubes Ocubes
        let nO : ℝ := (QO.card : ℝ)
        let shifts := shiftVectors d L s
        let avgFe : ℝ := (∑ τ ∈ shifts, localFe d L U T μ μL (gasPhi O w τ) f) / (shifts.card : ℝ)
        let avgW : ℝ := (∑ τ ∈ shifts, ∑ W : Finset (Torus d L),
          f.heavyLaw W * ∑ x ∈ W, (gasPhi O w τ x) ^ 2) / (shifts.card : ℝ)
        let avgVol : ℝ := (∑ τ ∈ shifts, ∑ x : Torus d L, (gasPhi O w τ x) ^ 2) / (shifts.card : ℝ)
        let pe : ℝ :=
          C41 * ((1 : ℝ) / (w : ℝ) + b + (w : ℝ) * η) * ((s ^ (d - 1) : ℕ) : ℝ) * nO +
            (C41 / (s : ℝ)) * ∑ q ∈ QO, ∑ W : Finset (Torus d L), f.heavyLaw W *
              ((w : ℝ) * (bdryCardTouching W (cubeSites L s q) : ℝ) +
                ((W ∩ cubeSites L s q).card : ℝ))
        phiE d L U T μ μL b s * avgVol - pe - errL * ((L ^ d : ℕ) : ℝ) ≤
          avgFe + ((1 : ℝ) / (s : ℝ)) * max 0 (avgW - 3 * b * avgVol))
    (h42 : letI : NeZero (L / s) := hgrid ⟨0, hk0⟩
      ∀ (Ocubes : Finset (Torus d (L / s))),
        let O := unionCubes L s Ocubes
        let QO := boundaryCubes Ocubes
        let nO : ℝ := (QO.card : ℝ)
        let shifts := shiftVectors d L s
        let avgFh : ℝ :=
          (∑ τ ∈ shifts, localFh d L U T μ μL (O.image (· + τ)) f) / (shifts.card : ℝ)
        let avgOm : ℝ := (∑ τ ∈ shifts, ∑ W : Finset (Torus d L),
          f.heavyLaw W * (((O.image (· + τ)) \ W).card : ℝ)) / (shifts.card : ℝ)
        let avgVol : ℝ := (∑ τ ∈ shifts, ((O.image (· + τ)).card : ℝ)) / (shifts.card : ℝ)
        phiH d L U T μ μL b s * avgVol - C42 * b * ((s ^ (d - 1) : ℕ) : ℝ) * nO ≤
          avgFh + ((1 : ℝ) / (s : ℝ)) * max 0 (avgOm - 3 * b * avgVol))
    (hcnt : letI : NeZero (L / s) := hgrid ⟨0, hk0⟩
      let kind : Torus d (L / s) → BlockLabel := leafCubeKind hk0 lam
      ∀ r' : ℕ, 1 ≤ r' →
        ((Finset.univ.filter fun q : Torus d (L / s) =>
          contourDist kind q ≤ (r' : WithTop ℕ)).card : ℝ) ≤
          C51 * ((r' : ℝ) ^ d) * (payCount hk0 lam : ℝ))
    (r : ℕ) (hr10 : 10 ≤ r) (hrM : r + 2 ≤ M) :
    letI : NeZero (L / s) := hgrid ⟨0, hk0⟩
    let kind : Torus d (L / s) → BlockLabel := leafCubeKind hk0 lam
    let Qe := boundaryCubes (farCubes kind .e r)
    let Qh := boundaryCubes (farCubes kind .h r)
    let Jr := Finset.univ.filter fun q : Torus d (L / s) =>
      contourDist kind q ≤ ((r - 5 : ℕ) : WithTop ℕ)
    let Bq : Torus d (L / s) → ℝ := fun q =>
      ∑ W : Finset (Torus d L), f.heavyLaw W * (bdryCardTouching W (cubeSites L s q) : ℝ)
    let Eq : Torus d (L / s) → ℝ := fun q =>
      ∑ W : Finset (Torus d L), f.heavyLaw W *
        ∑ x ∈ W, if gridCube s x = q then (f.dm W x x).re else 0
    let Kb : ℝ := C41 + C41 * ((2 ^ d : ℕ) : ℝ) + ((2 ^ d : ℕ) : ℝ) +
      C42 + ((2 ^ d : ℕ) : ℝ) + 4 * (d : ℝ) * (3 * (d : ℝ) + Mp) * ((2 ^ d : ℕ) : ℝ)
    let Kw : ℝ := C41 + 16 * ((d : ℝ) ^ 2) * ((2 ^ d : ℕ) : ℝ)
    let KB : ℝ := C41 + 4 * (d : ℝ) * c
    let KE : ℝ := 12 * ((d : ℝ) ^ 2)
    ∃ (φ ψ : Torus d L → ℝ) (A : Finset (Torus d L)),
      (∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x ∈ A, φ x = 0) ∧
      (∀ x, φ x ^ 2 + indR (heavyInterior A) x + ψ x ^ 2 = 1) ∧
      phiE d L U T μ μL b s * (∑ x : Torus d L, φ x ^ 2 + (A.card : ℝ)) +
          (c / 4) * (∑ W : Finset (Torus d L), f.heavyLaw W *
            ((Finset.univ.filter fun p : Torus d L × Torus d L =>
              p.1 ∉ W ∧ p.2 ∈ W ∧ torusAdj p.1 p.2 ∧ p.1 ∈ Z ∧ p.2 ∈ Z).card : ℝ)) +
          (c / 8) * (∑ q ∈ Jr, Bq q) + (1 / 2) * (∑ q ∈ Jr, Eq q) -
          ((Kb * b + Kw / (w : ℝ) + C41 * (w : ℝ) * η) * ((s ^ (d - 1) : ℕ) : ℝ) *
              ((Qe.card : ℝ) + (Qh.card : ℝ)) +
            (KB * (w : ℝ) / (s : ℝ)) * (∑ q ∈ Qe, Bq q) +
            (KE / (s : ℝ)) * (∑ q ∈ Qh, Eq q) +
            4 * C51 * ((2 ^ d : ℕ) : ℝ) * ((M : ℝ) ^ d) * (s : ℝ) * η *
              ((s ^ (d - 1) : ℕ) : ℝ) * (payCount hk0 lam : ℝ) +
            errL * ((L ^ d : ℕ) : ℝ)) ≤
        localFe d L U T μ μL φ f + localFh d L U T μ μL A f +
          ∑ W : Finset (Torus d L), f.heavyLaw W * restGain c μ φ ψ A W (f.dm W) -
          (η + T * Real.log 2) * (∑ x : Torus d L, ψ x ^ 2 + ((restSites φ A).card : ℝ)) := by
  classical
  have : NeZero (L / s) := hgrid ⟨0, hk0⟩
  have : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
  have hd1 : 1 ≤ d := by omega
  have hs0 : 0 < s := by omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs0
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  have hs_dvd : s ∣ L := dvd_trans (levelSide_dvd_of_le_reg s (le_refl 1) hk0) hdiv
  have hs_le_L : s ≤ L := by
    have h1 : s = levelSide s 1 := rfl
    have h2 : levelSide s 1 ≤ levelSide s k := levelSide_mono' hs0 (by omega)
    omega
  set kind : Torus d (L / s) → BlockLabel := leafCubeKind hk0 lam
  set Oe := farCubes kind .e r
  set Oh := farCubes kind .h r
  set Oe_s := unionCubes L s Oe
  set Oh_s := unionCubes L s Oh
  set Qe := boundaryCubes Oe
  set Qh := boundaryCubes Oh
  set Sh := shiftVectors d L s
  have hSh_card : Sh.card = s ^ d := card_shiftVectors hs_le_L
  have hSh_pos : 0 < Sh.card := by rw [hSh_card]; exact Nat.pow_pos hs0
  have hSh_cast : (Sh.card : ℝ) = ((s ^ d : ℕ) : ℝ) := by exact_mod_cast hSh_card
  have hsd_split : ((s ^ d : ℕ) : ℝ) = ((s ^ (d - 1) : ℕ) : ℝ) * (s : ℝ) := by
    have e : s ^ d = s ^ (d - 1) * s := by rw [← pow_succ]; congr 1; omega
    rw [e, Nat.cast_mul]
  have h2sd : (((2 * s) ^ d : ℕ) : ℝ) = ((2 ^ d : ℕ) : ℝ) * (((s ^ (d - 1) : ℕ) : ℝ) * (s : ℝ)) := by
    rw [mul_pow, Nat.cast_mul, hsd_split]
  have hdens : ∀ W, 0 < f.heavyLaw W →
      (∀ q ∈ Qe, ((W ∩ cubeSites L s q).card : ℝ) ≤ b * ((cubeSites (d := d) L s q).card : ℝ)) ∧
      (∀ q ∈ Qh, (((Finset.univ \ W) ∩ cubeSites L s q).card : ℝ) ≤
        b * ((cubeSites (d := d) L s q).card : ℝ)) ∧
      (∑ q ∈ innerCubes Oe, ((W ∩ cubeSites L s q).card : ℝ) ≤
        2 * b * ∑ q ∈ innerCubes Oe, ((cubeSites (d := d) L s q).card : ℝ)) ∧
      (∑ q ∈ innerCubes Oh, (((Finset.univ \ W) ∩ cubeSites L s q).card : ℝ) ≤
        2 * b * ∑ q ∈ innerCubes Oh, ((cubeSites (d := d) L s q).card : ℝ)) := by
    intro W hW
    have h := leaf_density_bounds hd hk hM hMs hdiv hL3 b hb0 hb1 hk0 W r (by omega) hrM
    rwa [hf W hW] at h
  -- Step A: pick shift `τ ∈ Sh` for electron region `Oe`
  have hpen_e : max 0 ((∑ τ ∈ Sh, ∑ W : Finset (Torus d L),
      f.heavyLaw W * ∑ x ∈ W, (gasPhi Oe_s w τ x) ^ 2) / (Sh.card : ℝ) -
      3 * b * ((∑ τ ∈ Sh, ∑ x : Torus d L, (gasPhi Oe_s w τ x) ^ 2) / (Sh.card : ℝ))) ≤
      (Qe.card : ℝ) * (b * (((2 * s) ^ d : ℕ) : ℝ)) := by
    refine penalty_le hs_dvd hs0 Oe f.heavyLaw f.heavyLaw_nonneg f.heavyLaw_sum (fun W => W) b
      hb0.le (fun W hW => (hdens W hW).2.2.1) (fun W hW => (hdens W hW).1) Sh hSh_pos
      (fun τ x => (gasPhi Oe_s w τ x) ^ 2) (fun _ _ => sq_nonneg _)
      (fun τ x => by
        rw [gasPhi_eq_sin]
        have := sin_angle_mem (Oe_s.image (· + τ)) w x
        nlinarith)
      (fun τ hτ x hx => by
        rw [gasPhi_eq_sin]
        have hne : Oe_s.image (· + τ) ≠ Finset.univ :=
          farCubes_shift_ne_univ hs0 hdiv hk0 lam hpay .e r τ
        have hdeep := deep_of_inner hs_dvd hs0 (show 2 * w ≤ s by omega) Oe hτ hx hne
        change 2 * w < distToComp (Oe_s.image (· + τ)) x at hdeep
        have hnl : ¬ inLayer (Oe_s.image (· + τ)) (2 * w) x := fun h => by have := h.2.2; omega
        rcases gasAngle_of_not_layer hw (Oe_s.image (· + τ)) x hnl with ⟨_, hnx⟩ | hang
        · exfalso
          exact hnx ((distToComp_pos_iff hne x).mp (by omega))
        · rw [hang, Real.sin_pi_div_two]; norm_num)
      (fun τ hτ x hni hnb => by
        rw [gasPhi_eq_sin]
        have hnx : x ∉ Oe_s.image (· + τ) := by
          intro hx
          rw [mem_shift_iff, mem_unionCubes_iff hs_dvd] at hx
          rcases inner_or_boundary Oe (gridCube_shift_near hs_dvd hs0 (Nat.zero_le s) hτ
            (linf_self x 0)) hx with h1 | h2
          · exact hni h1
          · exact hnb h2
        rw [gasAngle_of_notMem hw _ x hnx, Real.sin_zero]; norm_num)
  set Bq : Torus d (L / s) → ℝ := fun q =>
    ∑ W : Finset (Torus d L), f.heavyLaw W * (bdryCardTouching W (cubeSites L s q) : ℝ)
  set Eq : Torus d (L / s) → ℝ := fun q =>
    ∑ W : Finset (Torus d L), f.heavyLaw W *
      ∑ x ∈ W, if gridCube s x = q then (f.dm W x x).re else 0
  have hW_cap_bound : ∑ q ∈ Qe, ∑ W : Finset (Torus d L), f.heavyLaw W *
      ((W ∩ cubeSites L s q).card : ℝ) ≤ (Qe.card : ℝ) * (b * (((2 * s) ^ d : ℕ) : ℝ)) := by
    calc ∑ q ∈ Qe, ∑ W : Finset (Torus d L), f.heavyLaw W * ((W ∩ cubeSites L s q).card : ℝ)
        ≤ ∑ q ∈ Qe, ∑ W : Finset (Torus d L), f.heavyLaw W * (b * (((2 * s) ^ d : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun W _ => ?_
          rcases (f.heavyLaw_nonneg W).eq_or_lt with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ?_ hpos.le
            exact ((hdens W hpos).1 q hq).trans
              (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_cubeSites_le_reg hs_dvd hs0 q)) hb0.le)
      _ = (Qe.card : ℝ) * (b * (((2 * s) ^ d : ℕ) : ℝ)) := by
          simp only [← Finset.sum_mul, f.heavyLaw_sum, one_mul, Finset.sum_const, nsmul_eq_mul]
          ring
  have h41_e := h41 Oe
  dsimp only at h41_e
  set Ee : ℝ := (C41 * ((1 : ℝ) / (w : ℝ) + b + (w : ℝ) * η) +
      (C41 + 1) * ((2 ^ d : ℕ) : ℝ) * b) * ((s ^ (d - 1) : ℕ) : ℝ) * (Qe.card : ℝ) +
      (C41 * (w : ℝ) / (s : ℝ)) * (∑ q ∈ Qe, Bq q) + errL * ((L ^ d : ℕ) : ℝ)
  have h41_clean : phiE d L U T μ μL b s *
      ((∑ τ ∈ Sh, ∑ x : Torus d L, (gasPhi Oe_s w τ x) ^ 2) / (Sh.card : ℝ)) - Ee ≤
      (∑ τ ∈ Sh, localFe d L U T μ μL (gasPhi Oe_s w τ) f) / (Sh.card : ℝ) := by
    have hpe_le :
        C41 * ((1 : ℝ) / (w : ℝ) + b + (w : ℝ) * η) * ((s ^ (d - 1) : ℕ) : ℝ) * (Qe.card : ℝ) +
          (C41 / (s : ℝ)) * ∑ q ∈ Qe, ∑ W : Finset (Torus d L), f.heavyLaw W *
            ((w : ℝ) * (bdryCardTouching W (cubeSites L s q) : ℝ) +
              ((W ∩ cubeSites L s q).card : ℝ)) +
          ((1 : ℝ) / (s : ℝ)) * ((Qe.card : ℝ) * (b * (((2 * s) ^ d : ℕ) : ℝ))) +
          errL * ((L ^ d : ℕ) : ℝ) ≤ Ee := by
      have hsplit : ∑ q ∈ Qe, ∑ W : Finset (Torus d L), f.heavyLaw W *
          ((w : ℝ) * (bdryCardTouching W (cubeSites L s q) : ℝ) +
            ((W ∩ cubeSites L s q).card : ℝ)) =
          (w : ℝ) * (∑ q ∈ Qe, Bq q) +
          ∑ q ∈ Qe, ∑ W : Finset (Torus d L), f.heavyLaw W * ((W ∩ cubeSites L s q).card : ℝ) := by
        simp only [mul_add, Finset.sum_add_distrib, Bq, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun W _ => by ring
      rw [hsplit]
      have h1 := mul_le_mul_of_nonneg_left hW_cap_bound (div_nonneg hC41.le hs_pos.le)
      have h2 : (C41 / (s : ℝ)) * ((Qe.card : ℝ) * (b * (((2 * s) ^ d : ℕ) : ℝ))) +
          ((1 : ℝ) / (s : ℝ)) * ((Qe.card : ℝ) * (b * (((2 * s) ^ d : ℕ) : ℝ))) =
          (C41 + 1) * ((2 ^ d : ℕ) : ℝ) * b * ((s ^ (d - 1) : ℕ) : ℝ) * (Qe.card : ℝ) := by
        rw [h2sd]; field_simp [hs_pos.ne']
      have h3 : (C41 / (s : ℝ)) * ((w : ℝ) * ∑ q ∈ Qe, Bq q) =
          (C41 * (w : ℝ) / (s : ℝ)) * ∑ q ∈ Qe, Bq q := by ring
      dsimp only [Ee]
      linarith
    have hpen_mul := mul_le_mul_of_nonneg_left hpen_e (div_nonneg zero_le_one hs_pos.le)
    linarith
  set ge : Torus d L → ℝ := fun τ =>
    ∑ W : Finset (Torus d L), f.heavyLaw W *
      (c * bondSum W (fun x => if inLayer (Oe_s.image (· + τ)) (2 * w) x then 1 else 0) +
        4 * (d : ℝ) / (w : ℝ) ^ 2 *
          ∑ x : Torus d L, if inLayer (Oe_s.image (· + τ)) (2 * w) x then 1 else 0)
  set Ge : ℝ := (4 * (d : ℝ) * c * (w : ℝ) / (s : ℝ)) * (∑ q ∈ Qe, Bq q) +
    (16 * ((d : ℝ) ^ 2) * ((2 ^ d : ℕ) : ℝ) / (w : ℝ)) * ((s ^ (d - 1) : ℕ) : ℝ) * (Qe.card : ℝ)
  have hge_sum : ∑ τ ∈ Sh, ge τ ≤ (Sh.card : ℝ) * Ge := by
    have h1 := sum_gas_loss_le hd1 hs_dvd hs0 (show 2 * w ≤ s by omega) Oe f.heavyLaw
      f.heavyLaw_nonneg f.heavyLaw_sum c (4 * (d : ℝ) / (w : ℝ) ^ 2) hc.le (by positivity)
    refine h1.trans (le_of_eq ?_)
    have hcomm : ∑ W : Finset (Torus d L), f.heavyLaw W *
        ∑ q ∈ Qe, (bdryCardTouching W (cubeSites L s q) : ℝ) = ∑ q ∈ Qe, Bq q := by
      simp only [Finset.mul_sum, Bq]
      exact Finset.sum_comm
    rw [hcomm, hSh_cast, hsd_split, h2sd]
    dsimp only [Ge]
    push_cast
    field_simp [hs_pos.ne', hw_pos.ne']
    ring
  obtain ⟨τ, hτ, hτ_bound⟩ := pick_shift Sh hSh_pos
    (fun τ => ∑ x : Torus d L, (gasPhi Oe_s w τ x) ^ 2)
    (fun τ => localFe d L U T μ μL (gasPhi Oe_s w τ) f) ge
    (phiE d L U T μ μL b s) Ee Ge h41_clean hge_sum
  -- Step B: pick shift `τ' ∈ Sh` for heavy region `Oh`
  have hpen_h : max 0 ((∑ τ' ∈ Sh, ∑ W : Finset (Torus d L),
      f.heavyLaw W * (((Oh_s.image (· + τ')) \ W).card : ℝ)) / (Sh.card : ℝ) -
      3 * b * ((∑ τ' ∈ Sh, ((Oh_s.image (· + τ')).card : ℝ)) / (Sh.card : ℝ))) ≤
      (Qh.card : ℝ) * (b * (((2 * s) ^ d : ℕ) : ℝ)) := by
    have hrew1 : ∀ τ' W, (((Oh_s.image (· + τ')) \ W).card : ℝ) =
        ∑ x ∈ Finset.univ \ W, if x ∈ Oh_s.image (· + τ') then (1 : ℝ) else 0 := by
      intro τ' W
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext x
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact and_comm
    have hrew2 : ∀ τ', ((Oh_s.image (· + τ')).card : ℝ) =
        ∑ x : Torus d L, if x ∈ Oh_s.image (· + τ') then (1 : ℝ) else 0 := by
      intro τ'
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp only [hrew1, hrew2]
    refine penalty_le hs_dvd hs0 Oh f.heavyLaw f.heavyLaw_nonneg f.heavyLaw_sum
      (fun W => Finset.univ \ W) b hb0.le (fun W hW => (hdens W hW).2.2.2)
      (fun W hW => (hdens W hW).2.1) Sh hSh_pos
      (fun τ' x => if x ∈ Oh_s.image (· + τ') then 1 else 0)
      (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)
      (fun τ' hτ' x hx => by
        rw [if_pos]
        rw [mem_shift_iff, mem_unionCubes_iff hs_dvd]
        exact (Finset.mem_filter.mp hx).2 _ (gridCube_shift_near hs_dvd hs0 (Nat.zero_le s) hτ'
          (linf_self x 0)))
      (fun τ' hτ' x hni hnb => by
        rw [if_neg]
        intro hx
        rw [mem_shift_iff, mem_unionCubes_iff hs_dvd] at hx
        rcases inner_or_boundary Oh (gridCube_shift_near hs_dvd hs0 (Nat.zero_le s) hτ'
          (linf_self x 0)) hx with h1 | h2
        · exact hni h1
        · exact hnb h2)
  have h42_h := h42 Oh
  dsimp only at h42_h
  rw [← hcoex] at h42_h
  set Eh : ℝ := (C42 + ((2 ^ d : ℕ) : ℝ)) * b * ((s ^ (d - 1) : ℕ) : ℝ) * (Qh.card : ℝ)
  have h42_clean : phiE d L U T μ μL b s *
      ((∑ τ' ∈ Sh, ((Oh_s.image (· + τ')).card : ℝ)) / (Sh.card : ℝ)) - Eh ≤
      (∑ τ' ∈ Sh, localFh d L U T μ μL (Oh_s.image (· + τ')) f) / (Sh.card : ℝ) := by
    have hpen_mul := mul_le_mul_of_nonneg_left hpen_h (div_nonneg zero_le_one hs_pos.le)
    have hEq_eh : C42 * b * ((s ^ (d - 1) : ℕ) : ℝ) * (Qh.card : ℝ) +
        ((1 : ℝ) / (s : ℝ)) * ((Qh.card : ℝ) * (b * (((2 * s) ^ d : ℕ) : ℝ))) = Eh := by
      rw [h2sd]; dsimp only [Eh]; field_simp [hs_pos.ne']
    linarith
  set gh : Torus d L → ℝ := fun τ' =>
    ∑ W : Finset (Torus d L), f.heavyLaw W *
      (3 * (d : ℝ) * ∑ x : Torus d L, (f.dm W x x).re *
          (if inLayer (Oh_s.image (· + τ')) 2 x then 1 else 0) +
        |freePressureZero d μ| * ∑ x : Torus d L,
          if x ∈ W then 0 else if inLayer (Oh_s.image (· + τ')) 2 x then 1 else 0)
  set Gh : ℝ := (12 * ((d : ℝ) ^ 2) / (s : ℝ)) * (∑ q ∈ Qh, Eq q) +
    4 * (d : ℝ) * (3 * (d : ℝ) + Mp) * ((2 ^ d : ℕ) : ℝ) * b *
      ((s ^ (d - 1) : ℕ) : ℝ) * (Qh.card : ℝ)
  have hgh_sum : ∑ τ' ∈ Sh, gh τ' ≤ (Sh.card : ℝ) * Gh := by
    have h1 := sum_heavy_loss_le hd1 hs_dvd (show 2 ≤ s by omega) Oh f.heavyLaw
      f.heavyLaw_nonneg f.heavyLaw_sum (fun W x => (f.dm W x x).re)
      (fun W x => ⟨dm_diag_nonneg_reg (f.dm_admissible W).1 x,
        dm_diag_le_one_reg (f.dm_admissible W).1 x⟩)
      b (3 * (d : ℝ)) |freePressureZero d μ| hb0.le (by positivity) (abs_nonneg _)
      (fun W hW => (hdens W hW).2.1)
    refine h1.trans ?_
    have hcomm : ∑ W : Finset (Torus d L), f.heavyLaw W *
        ∑ x ∈ W, (if gridCube s x ∈ Qh then (f.dm W x x).re else 0) = ∑ q ∈ Qh, Eq q := by
      have hW : ∀ W : Finset (Torus d L),
          ∑ x ∈ W, (if gridCube s x ∈ Qh then (f.dm W x x).re else 0) =
          ∑ q ∈ Qh, ∑ x ∈ W, if gridCube s x = q then (f.dm W x x).re else 0 := by
        intro W
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : gridCube s x ∈ Qh
        · rw [if_pos hx, Finset.sum_ite_eq Qh (gridCube s x) (fun _ => (f.dm W x x).re), if_pos hx]
        · rw [if_neg hx, Finset.sum_ite_eq Qh (gridCube s x) (fun _ => (f.dm W x x).re), if_neg hx]
      simp only [hW, Finset.mul_sum, Eq]
      exact Finset.sum_comm
    rw [hcomm, hSh_cast, hsd_split, h2sd]
    have h2 : (3 * (d : ℝ) + |freePressureZero d μ|) *
        ((Qh.card : ℝ) * (b * (((2 ^ d : ℕ) : ℝ) * (((s ^ (d - 1) : ℕ) : ℝ) * (s : ℝ))))) ≤
        (3 * (d : ℝ) + Mp) *
        ((Qh.card : ℝ) * (b * (((2 ^ d : ℕ) : ℝ) * (((s ^ (d - 1) : ℕ) : ℝ) * (s : ℝ))))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left
      (add_le_add (le_refl (3 * (d : ℝ) * ∑ q ∈ Qh, Eq q)) h2)
      (Nat.cast_nonneg (d * (2 * 2 * s ^ (d - 1))))
    refine h3.trans (le_of_eq ?_)
    dsimp only [Gh]
    push_cast
    field_simp [hs_pos.ne']
    ring
  obtain ⟨τ', hτ', hτ'_bound⟩ := pick_shift Sh hSh_pos
    (fun τ' => ((Oh_s.image (· + τ')).card : ℝ))
    (fun τ' => localFh d L U T μ μL (Oh_s.image (· + τ')) f) gh
    (phiE d L U T μ μL b s) Eh Gh h42_clean hgh_sum
  -- Step C: construct `φ, ψ, A` and apply `surface_terms_ge`
  set Ae := Oe_s.image (· + τ)
  set A := Oh_s.image (· + τ')
  set φ : Torus d L → ℝ := gasPhi Oe_s w τ
  set ψ : Torus d L → ℝ := restCut Ae A w
  have hφ_sin : ∀ x, φ x = Real.sin (gasAngle Ae w x) := fun x => gasPhi_eq_sin Oe_s w τ x
  have hφ_fn : φ = fun x => Real.sin (gasAngle Ae w x) := funext hφ_sin
  have hdisj_eA : ∀ x ∈ A, x ∉ Ae := by
    intro x hxA hxAe
    rw [mem_shift_iff, mem_unionCubes_iff hs_dvd] at hxA hxAe
    have h1 := gridCube_shift_near hs_dvd hs0 (Nat.zero_le s) hτ' (linf_self x 0)
    have h2 := gridCube_shift_near hs_dvd hs0 (Nat.zero_le s) hτ (linf_self x 0)
    have hdist4 : torusLinfDist (gridCube s (x - τ')) (gridCube s (x - τ)) ≤ 4 :=
      linf_trans (linf_symm h1) h2
    have hkh := ((mem_farCubes kind .h r _).mp hxA)
    have hke := ((mem_farCubes kind .e r _).mp hxAe)
    have heq := kind_const kind 4 hdist4 (not_contourDist_mono (by omega) hkh.2)
    rw [hkh.1, hke.1] at heq
    cases heq
  have hφA_sin : ∀ x ∈ A, Real.sin (gasAngle Ae w x) = 0 := by
    intro x hx
    rw [gasAngle_of_notMem hw Ae x (hdisj_eA x hx), Real.sin_zero]
  have hφA : ∀ x ∈ A, φ x = 0 := fun x hx => by rw [hφ_sin x]; exact hφA_sin x hx
  have hψ_mem : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1 := fun x => restCut_mem Ae A w x
  have hcut : ∀ x, φ x ^ 2 + indR (heavyInterior A) x + ψ x ^ 2 = 1 := fun x => by
    rw [hφ_sin x]; exact cut_sum Ae A w hφA_sin x
  -- Define `Yr` and `Jr`
  set Yr := unionCubes L s (Finset.univ.filter fun q : Torus d (L / s) =>
    contourDist kind q ≤ ((r - 3 : ℕ) : WithTop ℕ))
  set Jr := Finset.univ.filter fun q : Torus d (L / s) =>
    contourDist kind q ≤ ((r - 5 : ℕ) : WithTop ℕ)
  have hYr_one : ∀ x ∈ Yr, ψ x = 1 := by
    intro x hx
    rw [mem_unionCubes_iff hs_dvd] at hx
    have hdx : contourDist kind (gridCube s x) ≤ ((r - 3 : ℕ) : WithTop ℕ) :=
      (Finset.mem_filter.mp hx).2
    have hnxAe : x ∉ Ae := by
      intro hmem
      rw [mem_shift_iff, mem_unionCubes_iff hs_dvd] at hmem
      have hnear := gridCube_shift_near hs_dvd hs0 (Nat.zero_le s) hτ (linf_self x 0)
      have hdist := contourDist_near kind (linf_symm hnear) hdx
      exact ((mem_farCubes kind .e r _).mp hmem).2
        (hdist.trans (WithTop.coe_le_coe.mpr (show 2 + (r - 3) ≤ r by omega)))
    have hnxA : x ∉ A := by
      intro hmem
      rw [mem_shift_iff, mem_unionCubes_iff hs_dvd] at hmem
      have hnear := gridCube_shift_near hs_dvd hs0 (Nat.zero_le s) hτ' (linf_self x 0)
      have hdist := contourDist_near kind (linf_symm hnear) hdx
      exact ((mem_farCubes kind .h r _).mp hmem).2
        (hdist.trans (WithTop.coe_le_coe.mpr (show 2 + (r - 3) ≤ r by omega)))
    have hnxI : x ∉ heavyInterior A := fun h => hnxA (heavyInterior_subset A h)
    dsimp [ψ, restCut]
    rw [if_neg hnxI, gasAngle_of_notMem hw Ae x hnxAe, Real.cos_zero]
  -- Apply `surface_terms_ge` and sum over `W`
  have hsurf_sum : (c / 2) * (∑ W : Finset (Torus d L), f.heavyLaw W * bondSum W (indR Yr)) +
      (1 / 2) * (∑ W : Finset (Torus d L), f.heavyLaw W *
        ∑ x ∈ W, indR Yr x * (f.dm W x x).re) - ge τ - gh τ' ≤
      ∑ W : Finset (Torus d L), f.heavyLaw W * restGain c μ φ ψ A W (f.dm W) := by
    have hW : ∀ W : Finset (Torus d L),
        f.heavyLaw W * ((c / 2) * bondSum W (indR Yr) +
          (1 / 2) * ∑ x ∈ W, indR Yr x * (f.dm W x x).re -
          (c * bondSum W (fun x => if inLayer Ae (2 * w) x then 1 else 0) +
            4 * (d : ℝ) / (w : ℝ) ^ 2 * ∑ x : Torus d L, if inLayer Ae (2 * w) x then 1 else 0) -
          (3 * (d : ℝ) * ∑ x : Torus d L, (f.dm W x x).re * (if inLayer A 2 x then 1 else 0) +
            |freePressureZero d μ| * ∑ x : Torus d L,
              if x ∈ W then 0 else if inLayer A 2 x then 1 else 0)) ≤
        f.heavyLaw W * restGain c μ φ ψ A W (f.dm W) := by
      intro W
      refine mul_le_mul_of_nonneg_left ?_ (f.heavyLaw_nonneg W)
      have hst := surface_terms_ge hw Ae A W Yr hφA_sin hYr_one (fun x => (f.dm W x x).re)
        (fun x => ⟨dm_diag_nonneg_reg (f.dm_admissible W).1 x,
          dm_diag_le_one_reg (f.dm_admissible W).1 x⟩)
        c |freePressureZero d μ| hc.le (abs_nonneg _)
      unfold restGain
      rw [hφ_fn]
      exact hst
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun W _ => hW W
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
    have e1 : ∑ W : Finset (Torus d L), f.heavyLaw W * (c / 2 * bondSum W (indR Yr)) =
        c / 2 * ∑ W : Finset (Torus d L), f.heavyLaw W * bondSum W (indR Yr) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun W _ => by ring
    have e2 : ∑ W : Finset (Torus d L), f.heavyLaw W *
        (1 / 2 * ∑ x ∈ W, indR Yr x * (f.dm W x x).re) =
        1 / 2 * ∑ W : Finset (Torus d L), f.heavyLaw W *
          ∑ x ∈ W, indR Yr x * (f.dm W x x).re := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun W _ => by ring
    rw [e1, e2] at hsum
    dsimp only [ge, gh]
    simp only [mul_add, Finset.sum_add_distrib]
    exact hsum
  -- Lower bound `bondSum W (indR Yr)` by Z-bonds and `Jr` touching bonds
  have hZ_sub_Yr : ∀ x ∈ Z, x ∈ Yr := by
    intro x hx
    obtain ⟨q, hxq, hq1⟩ := hZ x hx
    rw [mem_unionCubes_iff hs_dvd, Finset.mem_filter, (mem_cubeSites_iff_reg hs_dvd x q).mp hxq]
    exact ⟨Finset.mem_univ _, hq1.trans (WithTop.coe_le_coe.mpr (show 1 ≤ r - 3 by omega))⟩
  have hZ_le_Yr : ∑ W : Finset (Torus d L), f.heavyLaw W *
      ((Finset.univ.filter fun p : Torus d L × Torus d L =>
        p.1 ∉ W ∧ p.2 ∈ W ∧ torusAdj p.1 p.2 ∧ p.1 ∈ Z ∧ p.2 ∈ Z).card : ℝ) ≤
      ∑ W : Finset (Torus d L), f.heavyLaw W * bondSum W (indR Yr) := by
    refine Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left ?_ (f.heavyLaw_nonneg W)
    have h1 : bondSum W (indR Yr) =
        ((((Finset.univ : Finset (Torus d L)).product Finset.univ).filter
          fun e : Torus d L × Torus d L =>
          e.1 ∉ W ∧ e.2 ∈ W ∧ torusAdj e.1 e.2 ∧ e.1 ∈ Yr).card : ℝ) := by
      unfold indR; exact bondSum_eq_card W (fun x => x ∈ Yr)
    rw [h1]
    exact_mod_cast Finset.card_le_card fun p hp => by
      obtain ⟨-, h1, h2, h3, h4, -⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        h1, h2, h3, hZ_sub_Yr p.1 h4⟩
  have hJr_touch : ∑ q ∈ Jr, Bq q ≤
      2 * ∑ W : Finset (Torus d L), f.heavyLaw W * bondSum W (indR Yr) := by
    have hcomm : ∑ q ∈ Jr, Bq q = ∑ W : Finset (Torus d L), f.heavyLaw W *
        ∑ q ∈ Jr, (bdryCardTouching W (cubeSites L s q) : ℝ) := by
      simp only [Bq, Finset.mul_sum]; exact Finset.sum_comm
    rw [hcomm, Finset.mul_sum]
    refine Finset.sum_le_sum fun W _ => ?_
    have h1 := touching_le_bondSum hs_dvd Jr W Yr (fun x y hxy hJ => by
      rw [mem_unionCubes_iff hs_dvd, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hJ with hx | hy
      · exact (Finset.mem_filter.mp hx).2.trans (WithTop.coe_le_coe.mpr (show r - 5 ≤ r - 3 by omega))
      · obtain ⟨e, he, hye⟩ := linf_exists (linf_of_torusAdj hxy)
        have hnear : torusLinfDist (gridCube s x) (gridCube s y) ≤ 2 :=
          gridCube_near hs_dvd hs0 x y e (fun j => by have := he j; constructor <;> omega) hye
        exact (contourDist_near kind hnear (Finset.mem_filter.mp hy).2).trans
          (WithTop.coe_le_coe.mpr (show 2 + (r - 5) ≤ r - 3 by omega)))
    have h2 := mul_le_mul_of_nonneg_left h1 (f.heavyLaw_nonneg W)
    linarith
  have hJr_E : ∑ q ∈ Jr, Eq q ≤
      ∑ W : Finset (Torus d L), f.heavyLaw W * ∑ x ∈ W, indR Yr x * (f.dm W x x).re := by
    have hcomm : ∑ q ∈ Jr, Eq q = ∑ W : Finset (Torus d L), f.heavyLaw W *
        ∑ x ∈ W, (if gridCube s x ∈ Jr then (f.dm W x x).re else 0) := by
      have hW : ∀ W : Finset (Torus d L),
          ∑ x ∈ W, (if gridCube s x ∈ Jr then (f.dm W x x).re else 0) =
          ∑ q ∈ Jr, ∑ x ∈ W, if gridCube s x = q then (f.dm W x x).re else 0 := by
        intro W
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : gridCube s x ∈ Jr
        · rw [if_pos hx, Finset.sum_ite_eq Jr (gridCube s x) (fun _ => (f.dm W x x).re), if_pos hx]
        · rw [if_neg hx, Finset.sum_ite_eq Jr (gridCube s x) (fun _ => (f.dm W x x).re), if_neg hx]
      simp only [hW, Finset.mul_sum, Eq]
      exact Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_)
      (f.heavyLaw_nonneg W)
    have hnn := dm_diag_nonneg_reg (f.dm_admissible W).1 x
    unfold indR
    by_cases hx : gridCube s x ∈ Jr
    · have hxY : x ∈ Yr := by
        rw [mem_unionCubes_iff hs_dvd, Finset.mem_filter]
        exact ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hx).2.trans (WithTop.coe_le_coe.mpr (show r - 5 ≤ r - 3 by omega))⟩
      rw [if_pos hx, if_pos hxY, one_mul]
    · rw [if_neg hx]
      split_ifs <;> linarith
  have hrest_err : (η + T * Real.log 2) * (∑ x : Torus d L, ψ x ^ 2 + ((restSites φ A).card : ℝ)) ≤
      4 * C51 * ((2 ^ d : ℕ) : ℝ) * ((M : ℝ) ^ d) * (s : ℝ) * η *
        ((s ^ (d - 1) : ℕ) : ℝ) * (payCount hk0 lam : ℝ) :=
    rest_vol_bound hd hw hws hr10 hrM hdiv hk0 lam hpay hC51 hη0 hT0 hTle (hcnt M (by omega)) hτ hτ'
  -- Combine everything!
  refine ⟨φ, ψ, A, hψ_mem, hφA, hcut, ?_⟩
  have hgain_Z : (c / 4) * (∑ W : Finset (Torus d L), f.heavyLaw W *
      ((Finset.univ.filter fun p : Torus d L × Torus d L =>
        p.1 ∉ W ∧ p.2 ∈ W ∧ torusAdj p.1 p.2 ∧ p.1 ∈ Z ∧ p.2 ∈ Z).card : ℝ)) ≤
      (c / 4) * (∑ W : Finset (Torus d L), f.heavyLaw W * bondSum W (indR Yr)) :=
    mul_le_mul_of_nonneg_left hZ_le_Yr (by positivity)
  have hgain_B : (c / 8) * (∑ q ∈ Jr, Bq q) ≤
      (c / 4) * (∑ W : Finset (Torus d L), f.heavyLaw W * bondSum W (indR Yr)) := by
    have := mul_le_mul_of_nonneg_left hJr_touch (by positivity : (0 : ℝ) ≤ c / 8)
    linarith
  have hgain_E : (1 / 2) * (∑ q ∈ Jr, Eq q) ≤
      (1 / 2) * (∑ W : Finset (Torus d L), f.heavyLaw W * ∑ x ∈ W, indR Yr x * (f.dm W x x).re) :=
    mul_le_mul_of_nonneg_left hJr_E (by norm_num)
  have herr_alg : ∀ (C41 C42 dR p2d Mp c b wR η sR sd ne nh sumB sumE errN : ℝ),
      0 ≤ C41 → 0 ≤ C42 → 0 ≤ dR → 0 ≤ p2d → 0 ≤ Mp → 0 ≤ b → 0 < wR → 0 ≤ η →
      0 ≤ sd → 0 ≤ ne → 0 ≤ nh →
      ((C41 * (1 / wR + b + wR * η) + (C41 + 1) * p2d * b) * sd * ne +
          C41 * wR / sR * sumB + errN) +
        (4 * dR * c * wR / sR * sumB + 16 * dR ^ 2 * p2d / wR * sd * ne) +
        ((C42 + p2d) * b * sd * nh) +
        (12 * dR ^ 2 / sR * sumE + 4 * dR * (3 * dR + Mp) * p2d * b * sd * nh) ≤
      ((C41 + C41 * p2d + p2d + C42 + p2d + 4 * dR * (3 * dR + Mp) * p2d) * b +
        (C41 + 16 * dR ^ 2 * p2d) / wR + C41 * wR * η) * sd * (ne + nh) +
      (C41 + 4 * dR * c) * wR / sR * sumB + 12 * dR ^ 2 / sR * sumE + errN := by
    intro C41 C42 dR p2d Mp c b wR η sR sd ne nh sumB sumE errN
    intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    have ha : 0 ≤ (C42 + p2d + 4 * dR * (3 * dR + Mp) * p2d) * b * sd * ne := by positivity
    have hb : 0 ≤ ((C41 + C41 * p2d + p2d) * b + (C41 + 16 * dR ^ 2 * p2d) / wR +
        C41 * wR * η) * sd * nh := by positivity
    have hid :
        ((C41 * (1 / wR + b + wR * η) + (C41 + 1) * p2d * b) * sd * ne +
            C41 * wR / sR * sumB + errN) +
          (4 * dR * c * wR / sR * sumB + 16 * dR ^ 2 * p2d / wR * sd * ne) +
          ((C42 + p2d) * b * sd * nh) +
          (12 * dR ^ 2 / sR * sumE + 4 * dR * (3 * dR + Mp) * p2d * b * sd * nh) +
          (C42 + p2d + 4 * dR * (3 * dR + Mp) * p2d) * b * sd * ne +
          ((C41 + C41 * p2d + p2d) * b + (C41 + 16 * dR ^ 2 * p2d) / wR +
            C41 * wR * η) * sd * nh =
        ((C41 + C41 * p2d + p2d + C42 + p2d + 4 * dR * (3 * dR + Mp) * p2d) * b +
          (C41 + 16 * dR ^ 2 * p2d) / wR + C41 * wR * η) * sd * (ne + nh) +
        (C41 + 4 * dR * c) * wR / sR * sumB + 12 * dR ^ 2 / sR * sumE + errN := by ring
    linarith
  have herr_sum : Ee + Ge + Eh + Gh ≤
      ((C41 + C41 * ((2 ^ d : ℕ) : ℝ) + ((2 ^ d : ℕ) : ℝ) + C42 + ((2 ^ d : ℕ) : ℝ) +
          4 * (d : ℝ) * (3 * (d : ℝ) + Mp) * ((2 ^ d : ℕ) : ℝ)) * b +
        (C41 + 16 * ((d : ℝ) ^ 2) * ((2 ^ d : ℕ) : ℝ)) / (w : ℝ) + C41 * (w : ℝ) * η) *
        ((s ^ (d - 1) : ℕ) : ℝ) * ((Qe.card : ℝ) + (Qh.card : ℝ)) +
      ((C41 + 4 * (d : ℝ) * c) * (w : ℝ) / (s : ℝ)) * (∑ q ∈ Qe, Bq q) +
      (12 * ((d : ℝ) ^ 2) / (s : ℝ)) * (∑ q ∈ Qh, Eq q) + errL * ((L ^ d : ℕ) : ℝ) :=
    herr_alg C41 C42 (d : ℝ) ((2 ^ d : ℕ) : ℝ) Mp c b (w : ℝ) η (s : ℝ)
      ((s ^ (d - 1) : ℕ) : ℝ) (Qe.card : ℝ) (Qh.card : ℝ) (∑ q ∈ Qe, Bq q) (∑ q ∈ Qh, Eq q)
      (errL * ((L ^ d : ℕ) : ℝ)) hC41.le hC42.le (Nat.cast_nonneg _) (Nat.cast_nonneg _) hMp
      hb0.le hw_pos hη0.le (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hcombine : ∀ (p1 p2 gZ gB gE bY eY fe fh rg ee ge_t Ge' eh gh_t Gh' errTot rRest rErr : ℝ),
      p1 + ge_t - (ee + Ge') ≤ fe →
      p2 + gh_t - (eh + Gh') ≤ fh →
      (c / 2) * bY + (1 / 2) * eY - ge_t - gh_t ≤ rg →
      gZ ≤ (c / 4) * bY → gB ≤ (c / 4) * bY → gE ≤ (1 / 2) * eY →
      ee + Ge' + eh + Gh' ≤ errTot → rRest ≤ rErr →
      p1 + p2 + gZ + gB + gE - (errTot + rErr) ≤ fe + fh + rg - rRest := by
    intro p1 p2 gZ gB gE bY eY fe fh rg ee ge_t Ge' eh gh_t Gh' errTot rRest rErr
    intro h1 h2 h3 h4 h5 h6 h7 h8; linarith
  have hphi_add : phiE d L U T μ μL b s * (∑ x : Torus d L, φ x ^ 2 + (A.card : ℝ)) =
      phiE d L U T μ μL b s * (∑ x : Torus d L, φ x ^ 2) +
      phiE d L U T μ μL b s * (A.card : ℝ) := mul_add _ _ _
  rw [hphi_add]
  have hstep := hcombine
    (phiE d L U T μ μL b s * ∑ x : Torus d L, φ x ^ 2)
    (phiE d L U T μ μL b s * (A.card : ℝ))
    ((c / 4) * (∑ W : Finset (Torus d L), f.heavyLaw W *
      ((Finset.univ.filter fun p : Torus d L × Torus d L =>
        p.1 ∉ W ∧ p.2 ∈ W ∧ torusAdj p.1 p.2 ∧ p.1 ∈ Z ∧ p.2 ∈ Z).card : ℝ)))
    ((c / 8) * ∑ q ∈ Jr, Bq q)
    ((1 / 2) * ∑ q ∈ Jr, Eq q)
    (∑ W : Finset (Torus d L), f.heavyLaw W * bondSum W (indR Yr))
    (∑ W : Finset (Torus d L), f.heavyLaw W * ∑ x ∈ W, indR Yr x * (f.dm W x x).re)
    (localFe d L U T μ μL φ f) (localFh d L U T μ μL A f)
    (∑ W : Finset (Torus d L), f.heavyLaw W * restGain c μ φ ψ A W (f.dm W))
    Ee (ge τ) Ge Eh (gh τ') Gh
    (((C41 + C41 * ((2 ^ d : ℕ) : ℝ) + ((2 ^ d : ℕ) : ℝ) + C42 + ((2 ^ d : ℕ) : ℝ) +
          4 * (d : ℝ) * (3 * (d : ℝ) + Mp) * ((2 ^ d : ℕ) : ℝ)) * b +
        (C41 + 16 * ((d : ℝ) ^ 2) * ((2 ^ d : ℕ) : ℝ)) / (w : ℝ) + C41 * (w : ℝ) * η) *
        ((s ^ (d - 1) : ℕ) : ℝ) * ((Qe.card : ℝ) + (Qh.card : ℝ)) +
      ((C41 + 4 * (d : ℝ) * c) * (w : ℝ) / (s : ℝ)) * (∑ q ∈ Qe, Bq q) +
      (12 * ((d : ℝ) ^ 2) / (s : ℝ)) * (∑ q ∈ Qh, Eq q) + errL * ((L ^ d : ℕ) : ℝ))
    ((η + T * Real.log 2) * (∑ x : Torus d L, ψ x ^ 2 + ((restSites φ A).card : ℝ)))
    (4 * C51 * ((2 ^ d : ℕ) : ℝ) * ((M : ℝ) ^ d) * (s : ℝ) * η *
      ((s ^ (d - 1) : ℕ) : ℝ) * (payCount hk0 lam : ℝ))
    hτ_bound hτ'_bound hsurf_sum hgain_Z hgain_B hgain_E herr_sum hrest_err
  have hrearr : ∀ (p1 p2 gZ gB gE a1 a2 a3 a4 a5 : ℝ),
      p1 + p2 + gZ + gB + gE - (a1 + a2 + a3 + a4 + a5) =
      p1 + p2 + gZ + gB + gE - (a1 + a2 + a3 + a5 + a4) := fun _ _ _ _ _ _ _ _ _ _ => by ring
  rw [hrearr]
  exact hstep

private theorem exists_good_r {d L s M w : ℕ} [NeZero L] [NeZero (L / s)]
    (hd : 2 ≤ d) (hM : 20 ≤ M) (hs0 : 0 < s) (hw : 1 ≤ w)
    (kind : Torus d (L / s) → BlockLabel)
    (Bq Eq : Torus d (L / s) → ℝ)
    (hB0 : ∀ q, 0 ≤ Bq q) (hE0 : ∀ q, 0 ≤ Eq q)
    (hBmax : ∀ q, Bq q ≤ 4 * (d : ℝ) * (((2 * s) ^ d : ℕ) : ℝ))
    (hEmax : ∀ q, Eq q ≤ (((2 * s) ^ d : ℕ) : ℝ))
    {C51 S_d c Kb Kw Kη KB KE b η δ Pay : ℝ}
    (hC51 : 0 < C51) (hSd : 0 < S_d) (hc : 0 < c)
    (hKb : 0 ≤ Kb) (hKw : 0 ≤ Kw) (hKη : 0 ≤ Kη) (hKB : 0 ≤ KB) (hKE : 0 ≤ KE)
    (hb0 : 0 < b) (hη0 : 0 < η) (hδ0 : 0 < δ) (hPay : 0 ≤ Pay)
    (hSd_bound : ∑ r ∈ Finset.Icc 10 (M - 2), (1 / 2 : ℝ) ^ r * (((r + 2 : ℕ) : ℝ) ^ d) ≤ S_d)
    (hcnt : ∀ r' : ℕ, 1 ≤ r' →
      ((Finset.univ.filter fun q : Torus d (L / s) =>
        contourDist kind q ≤ (r' : WithTop ℕ)).card : ℝ) ≤ C51 * ((r' : ℝ) ^ d) * Pay)
    (hpar_b : 2048 * C51 * S_d * Kb * b ≤ δ / 4)
    (hpar_w : 2048 * C51 * S_d * Kw / (w : ℝ) ≤ δ / 4)
    (hpar_M : (1024 * 4096 * (d : ℝ) * ((2 ^ d : ℕ) : ℝ) * C51 * KB * (w : ℝ) +
        1024 * 1024 * ((2 ^ d : ℕ) : ℝ) * C51 * KE) * ((M : ℝ) ^ d) * (1 / 2 : ℝ) ^ M ≤ δ / 4)
    (hpar_sB : (KB * (w : ℝ) / (s : ℝ)) * 16 ≤ c / 256)
    (hpar_sE : (KE / (s : ℝ)) * 16 ≤ 1 / 64)
    (hpar_η : (2048 * C51 * S_d * Kη * (w : ℝ) +
        4 * C51 * ((2 ^ d : ℕ) : ℝ) * ((M : ℝ) ^ d) * (s : ℝ)) * η ≤ δ / 4) :
    ∃ r ∈ Finset.Icc 10 (M - 2),
      let Qe := boundaryCubes (farCubes kind .e r)
      let Qh := boundaryCubes (farCubes kind .h r)
      let Jr := Finset.univ.filter fun q : Torus d (L / s) =>
        contourDist kind q ≤ ((r - 5 : ℕ) : WithTop ℕ)
      (Kb * b + Kw / (w : ℝ) + Kη * (w : ℝ) * η) * ((s ^ (d - 1) : ℕ) : ℝ) *
          ((Qe.card : ℝ) + (Qh.card : ℝ)) +
        (KB * (w : ℝ) / (s : ℝ)) * (∑ q ∈ Qe, Bq q) +
        (KE / (s : ℝ)) * (∑ q ∈ Qh, Eq q) +
        4 * C51 * ((2 ^ d : ℕ) : ℝ) * ((M : ℝ) ^ d) * (s : ℝ) * η *
          ((s ^ (d - 1) : ℕ) : ℝ) * Pay ≤
      (c / 8) * (∑ q ∈ Jr, Bq q) + (1 / 2) * (∑ q ∈ Jr, Eq q) +
        δ * ((s ^ (d - 1) : ℕ) : ℝ) * Pay := by
  classical
  set I := Finset.Icc 10 (M - 2)
  have h10_mem : 10 ∈ I := Finset.mem_Icc.mpr ⟨le_refl 10, by omega⟩
  have hIne : I.Nonempty := ⟨10, h10_mem⟩
  set π : ℕ → ℝ := fun r => (1 / 2 : ℝ) ^ r
  have hπ_pos : ∀ r, 0 < π r := fun r => by dsimp [π]; positivity
  set Wtot : ℝ := ∑ r ∈ I, π r
  have hWtot_ge : (1 : ℝ) / 1024 ≤ Wtot := by
    have h1 := Finset.single_le_sum (f := π) (fun r _ => (hπ_pos r).le) h10_mem
    have e : (1 : ℝ) / 1024 = π 10 := by dsimp [π]; norm_num
    rw [e]
    exact h1
  have hWtot_inv : (1 : ℝ) ≤ 1024 * Wtot := by linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs0
  have h2sd_div : (((2 * s) ^ d : ℕ) : ℝ) / (s : ℝ) = ((2 ^ d : ℕ) : ℝ) * ((s ^ (d - 1) : ℕ) : ℝ) := by
    have e : s ^ d = s ^ (d - 1) * s := by rw [← pow_succ]; congr 1; omega
    rw [mul_pow, Nat.cast_mul, e, Nat.cast_mul]
    field_simp [hs_pos.ne']
  -- Key properties of `boundaryCubes (farCubes kind ℓ r)`
  have hbd_range : ∀ (ℓ : BlockLabel) (r : ℕ), 10 ≤ r → r ≤ M - 2 →
      ∀ q ∈ boundaryCubes (farCubes kind ℓ r),
        ∃ m : ℕ, contourDist kind q = (m : WithTop ℕ) ∧ r - 1 ≤ m ∧ m ≤ r + 2 ∧ 9 ≤ m ∧ m ≤ M := by
    intro ℓ r hr10 hrM q hq
    obtain ⟨-, hd_hi⟩ := boundary_far (by omega : 4 ≤ r) hq
    obtain ⟨-, ⟨q₁, hq₁, hqq₁⟩, -⟩ := Finset.mem_filter.mp hq
    have hd_lo : ¬ contourDist kind q ≤ ((r - 2 : ℕ) : WithTop ℕ) := by
      intro hc
      have h1 := contourDist_near kind (linf_symm hqq₁) hc
      exact ((mem_farCubes kind ℓ r q₁).mp hq₁).2
        (h1.trans (WithTop.coe_le_coe.mpr (show 2 + (r - 2) ≤ r by omega)))
    cases hdq : contourDist kind q with
    | top => rw [hdq] at hd_hi; exact absurd (top_le_iff.mp hd_hi) WithTop.coe_ne_top
    | coe m =>
        have hm_hi : m ≤ r + 2 := WithTop.coe_le_coe.mp (hdq ▸ hd_hi)
        have hm_lo : ¬ m ≤ r - 2 := fun h => hd_lo (hdq ▸ WithTop.coe_le_coe.mpr h)
        exact ⟨m, rfl, by omega, by omega, by omega, by omega⟩
  have hbd_weight : ∀ (ℓ : BlockLabel) (q : Torus d (L / s)) (m : ℕ),
      contourDist kind q = (m : WithTop ℕ) → 9 ≤ m →
      ∑ r ∈ I, (if q ∈ boundaryCubes (farCubes kind ℓ r) then π r else 0) ≤
        16 * (1 / 2 : ℝ) ^ m := by
    intro ℓ q m hdm hm9
    have hsub : I.filter (fun r => q ∈ boundaryCubes (farCubes kind ℓ r)) ⊆
        Finset.Icc (m - 2) (m + 1) := by
      intro r hr
      obtain ⟨hrI, hq⟩ := Finset.mem_filter.mp hr
      obtain ⟨hr10, hrM⟩ := Finset.mem_Icc.mp hrI
      obtain ⟨m', hm', h1, h2, -, -⟩ := hbd_range ℓ r hr10 hrM q hq
      have heq : m' = m := WithTop.coe_injective (hm'.symm.trans hdm)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_filter]
    calc ∑ r ∈ I.filter (fun r => q ∈ boundaryCubes (farCubes kind ℓ r)), π r
        ≤ ∑ r ∈ Finset.Icc (m - 2) (m + 1), π r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (hπ_pos _).le
      _ ≤ ∑ _r ∈ Finset.Icc (m - 2) (m + 1), (1 / 2 : ℝ) ^ (m - 2) := by
          refine Finset.sum_le_sum fun r hr => ?_
          dsimp [π]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_Icc.mp hr).1
      _ = ((Finset.Icc (m - 2) (m + 1)).card : ℝ) * (1 / 2 : ℝ) ^ (m - 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (1 / 2 : ℝ) ^ (m - 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Nat.card_Icc]; exact_mod_cast (show m + 1 + 1 - (m - 2) ≤ 4 by omega)
      _ = 16 * (1 / 2 : ℝ) ^ m := by
          have e : m = (m - 2) + 2 := by omega
          conv_rhs => rw [e]
          ring
  have hJr_weight : ∀ (q : Torus d (L / s)) (m : ℕ),
      contourDist kind q = (m : WithTop ℕ) → 9 ≤ m → m ≤ M - 7 →
      (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ m ≤
        ∑ r ∈ I, (if contourDist kind q ≤ ((r - 5 : ℕ) : WithTop ℕ) then π r else 0) := by
    intro q m hdm hm9 hmhi
    have hm5_mem : m + 5 ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h1 := Finset.single_le_sum
      (f := fun r => if contourDist kind q ≤ ((r - 5 : ℕ) : WithTop ℕ) then π r else 0)
      (fun r _ => by split_ifs <;> linarith [hπ_pos r]) hm5_mem
    have hcond : contourDist kind q ≤ (((m + 5) - 5 : ℕ) : WithTop ℕ) := by
      rw [hdm]; exact WithTop.coe_le_coe.mpr (show m ≤ m + 5 - 5 by omega)
    rw [if_pos hcond] at h1
    refine (le_of_eq ?_).trans h1
    dsimp [π]; ring
  -- Bound the weighted sum of `(ne + nh)`
  have hsum_n : ∑ r ∈ I, π r * (((boundaryCubes (farCubes kind .e r)).card : ℝ) +
      ((boundaryCubes (farCubes kind .h r)).card : ℝ)) ≤ 2 * C51 * S_d * Pay := by
    have hr_le : ∀ r ∈ I, ((boundaryCubes (farCubes kind .e r)).card : ℝ) +
        ((boundaryCubes (farCubes kind .h r)).card : ℝ) ≤
        2 * C51 * (((r + 2 : ℕ) : ℝ) ^ d) * Pay := by
      intro r hr
      have hr10 := (Finset.mem_Icc.mp hr).1
      have hsub : ∀ ℓ : BlockLabel, boundaryCubes (farCubes kind ℓ r) ⊆
          Finset.univ.filter fun q : Torus d (L / s) =>
            contourDist kind q ≤ ((r + 2 : ℕ) : WithTop ℕ) := fun ℓ q hq =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (boundary_far (by omega) hq).2⟩
      have he : ((boundaryCubes (farCubes kind .e r)).card : ℝ) ≤
          C51 * (((r + 2 : ℕ) : ℝ) ^ d) * Pay :=
        (Nat.cast_le.mpr (Finset.card_le_card (hsub .e))).trans (hcnt (r + 2) (by omega))
      have hh : ((boundaryCubes (farCubes kind .h r)).card : ℝ) ≤
          C51 * (((r + 2 : ℕ) : ℝ) ^ d) * Pay :=
        (Nat.cast_le.mpr (Finset.card_le_card (hsub .h))).trans (hcnt (r + 2) (by omega))
      linarith
    calc ∑ r ∈ I, π r * (((boundaryCubes (farCubes kind .e r)).card : ℝ) +
            ((boundaryCubes (farCubes kind .h r)).card : ℝ))
        ≤ ∑ r ∈ I, π r * (2 * C51 * (((r + 2 : ℕ) : ℝ) ^ d) * Pay) :=
          Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hr_le r hr) (hπ_pos r).le
      _ = 2 * C51 * Pay * ∑ r ∈ I, π r * (((r + 2 : ℕ) : ℝ) ^ d) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ 2 * C51 * Pay * S_d :=
          mul_le_mul_of_nonneg_left hSd_bound (by positivity)
      _ = 2 * C51 * S_d * Pay := by ring
  -- Bound the weighted sum of `B` and `E` costs against gains + tail
  have hJM_card := hcnt M (by omega)
  have hsum_BE : ∀ (ℓ : BlockLabel) (F : Torus d (L / s) → ℝ) (α γ Fmax : ℝ),
      (∀ q, 0 ≤ F q) → (∀ q, F q ≤ Fmax) → 0 ≤ α → 0 ≤ γ →
      α * 16 ≤ γ * (1 / 32 : ℝ) →
      ∑ r ∈ I, π r * (α * ∑ q ∈ boundaryCubes (farCubes kind ℓ r), F q) ≤
        ∑ r ∈ I, π r * (γ * ∑ q ∈ Finset.univ.filter (fun q : Torus d (L / s) =>
          contourDist kind q ≤ ((r - 5 : ℕ) : WithTop ℕ)), F q) +
        C51 * ((M : ℝ) ^ d) * Pay * Fmax * α * 1024 * (1 / 2 : ℝ) ^ M := by
    intro ℓ F α γ Fmax hF0 hFmax hα hγ hratio
    have hLHS : ∑ r ∈ I, π r * (α * ∑ q ∈ boundaryCubes (farCubes kind ℓ r), F q) =
        ∑ q : Torus d (L / s), F q * (α * ∑ r ∈ I,
          if q ∈ boundaryCubes (farCubes kind ℓ r) then π r else 0) := by
      have h1 : ∀ r ∈ I, π r * (α * ∑ q ∈ boundaryCubes (farCubes kind ℓ r), F q) =
          ∑ q : Torus d (L / s), F q * (α * if q ∈ boundaryCubes (farCubes kind ℓ r) then π r else 0) := by
        intro r _
        rw [Finset.mul_sum, Finset.mul_sum]
        have h2 : Finset.univ.filter (fun q => q ∈ boundaryCubes (farCubes kind ℓ r)) =
            boundaryCubes (farCubes kind ℓ r) := by ext q; simp
        have h3 : ∑ q : Torus d (L / s), F q *
            (α * if q ∈ boundaryCubes (farCubes kind ℓ r) then π r else 0) =
            ∑ q ∈ Finset.univ.filter (fun q => q ∈ boundaryCubes (farCubes kind ℓ r)),
              F q * (α * π r) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun q _ => ?_
          split_ifs <;> ring
        rw [h3, h2]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => by rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hRHS : ∑ r ∈ I, π r * (γ * ∑ q ∈ Finset.univ.filter (fun q : Torus d (L / s) =>
          contourDist kind q ≤ ((r - 5 : ℕ) : WithTop ℕ)), F q) =
        ∑ q : Torus d (L / s), F q * (γ * ∑ r ∈ I,
          if contourDist kind q ≤ ((r - 5 : ℕ) : WithTop ℕ) then π r else 0) := by
      have h1 : ∀ r ∈ I, π r * (γ * ∑ q ∈ Finset.univ.filter (fun q : Torus d (L / s) =>
            contourDist kind q ≤ ((r - 5 : ℕ) : WithTop ℕ)), F q) =
          ∑ q : Torus d (L / s), F q *
            (γ * if contourDist kind q ≤ ((r - 5 : ℕ) : WithTop ℕ) then π r else 0) := by
        intro r _
        rw [Finset.mul_sum, Finset.mul_sum]
        have h3 : ∑ q : Torus d (L / s), F q *
            (γ * if contourDist kind q ≤ ((r - 5 : ℕ) : WithTop ℕ) then π r else 0) =
            ∑ q ∈ Finset.univ.filter (fun q : Torus d (L / s) =>
              contourDist kind q ≤ ((r - 5 : ℕ) : WithTop ℕ)), F q * (γ * π r) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun q _ => ?_
          split_ifs <;> ring
        rw [h3]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => by rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hLHS, hRHS]
    have hpoint : ∀ q : Torus d (L / s),
        F q * (α * ∑ r ∈ I, if q ∈ boundaryCubes (farCubes kind ℓ r) then π r else 0) ≤
        F q * (γ * ∑ r ∈ I, if contourDist kind q ≤ ((r - 5 : ℕ) : WithTop ℕ) then π r else 0) +
        (if contourDist kind q ≤ (M : WithTop ℕ) then
          Fmax * α * 1024 * (1 / 2 : ℝ) ^ M else 0) := by
      intro q
      by_cases hex : ∃ r ∈ I, q ∈ boundaryCubes (farCubes kind ℓ r)
      · obtain ⟨r₀, hr₀I, hqr₀⟩ := hex
        obtain ⟨m, hdm, -, -, hm9, hmM⟩ := hbd_range ℓ r₀ (Finset.mem_Icc.mp hr₀I).1
          (Finset.mem_Icc.mp hr₀I).2 q hqr₀
        have hq_wt := hbd_weight ℓ q m hdm hm9
        by_cases hmlo : m ≤ M - 7
        · have hgain := hJr_weight q m hdm hm9 hmlo
          have h1 : α * ∑ r ∈ I, (if q ∈ boundaryCubes (farCubes kind ℓ r) then π r else 0) ≤
              γ * ∑ r ∈ I, (if contourDist kind q ≤ ((r - 5 : ℕ) : WithTop ℕ) then π r else 0) := by
            calc α * ∑ r ∈ I, (if q ∈ boundaryCubes (farCubes kind ℓ r) then π r else 0)
                ≤ α * (16 * (1 / 2 : ℝ) ^ m) := mul_le_mul_of_nonneg_left hq_wt hα
              _ = (α * 16) * (1 / 2 : ℝ) ^ m := by ring
              _ ≤ (γ * (1 / 32 : ℝ)) * (1 / 2 : ℝ) ^ m :=
                  mul_le_mul_of_nonneg_right hratio (by positivity)
              _ = γ * ((1 / 32 : ℝ) * (1 / 2 : ℝ) ^ m) := by ring
              _ ≤ γ * ∑ r ∈ I, (if contourDist kind q ≤ ((r - 5 : ℕ) : WithTop ℕ) then π r else 0) :=
                  mul_le_mul_of_nonneg_left hgain hγ
          have h2 := mul_le_mul_of_nonneg_left h1 (hF0 q)
          have htail_nn : (0 : ℝ) ≤ if contourDist kind q ≤ (M : WithTop ℕ) then
              Fmax * α * 1024 * (1 / 2 : ℝ) ^ M else 0 := by
            have hFmax0 : 0 ≤ Fmax := (hF0 q).trans (hFmax q)
            split_ifs <;> positivity
          linarith
        · have hcond : contourDist kind q ≤ (M : WithTop ℕ) := by
            rw [hdm]; exact WithTop.coe_le_coe.mpr hmM
          rw [if_pos hcond]
          have hpow : (1 / 2 : ℝ) ^ m ≤ 64 * (1 / 2 : ℝ) ^ M := by
            have e : M ≤ m + 6 := by omega
            have h1 : (1 / 2 : ℝ) ^ (m + 6) ≤ (1 / 2 : ℝ) ^ M :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) e
            have e2 : (1 / 2 : ℝ) ^ (m + 6) = (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ m := by ring
            linarith
          have hwt : α * ∑ r ∈ I, (if q ∈ boundaryCubes (farCubes kind ℓ r) then π r else 0) ≤
              α * 1024 * (1 / 2 : ℝ) ^ M := by
            calc α * ∑ r ∈ I, (if q ∈ boundaryCubes (farCubes kind ℓ r) then π r else 0)
                ≤ α * (16 * (1 / 2 : ℝ) ^ m) := mul_le_mul_of_nonneg_left hq_wt hα
              _ ≤ α * (16 * (64 * (1 / 2 : ℝ) ^ M)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by norm_num)) hα
              _ = α * 1024 * (1 / 2 : ℝ) ^ M := by ring
          have h1 : F q * (α * ∑ r ∈ I, if q ∈ boundaryCubes (farCubes kind ℓ r) then π r else 0) ≤
              Fmax * α * 1024 * (1 / 2 : ℝ) ^ M := by
            calc _ ≤ Fmax * (α * 1024 * (1 / 2 : ℝ) ^ M) :=
                  mul_le_mul (hFmax q) hwt (mul_nonneg hα (Finset.sum_nonneg fun r _ => by
                    split_ifs <;> linarith [hπ_pos r])) ((hF0 q).trans (hFmax q))
              _ = Fmax * α * 1024 * (1 / 2 : ℝ) ^ M := by ring
          have hgain_nn : 0 ≤ F q * (γ * ∑ r ∈ I,
              if contourDist kind q ≤ ((r - 5 : ℕ) : WithTop ℕ) then π r else 0) :=
            mul_nonneg (hF0 q) (mul_nonneg hγ (Finset.sum_nonneg fun r _ => by
              split_ifs <;> linarith [hπ_pos r]))
          linarith
      · have hzero : ∑ r ∈ I, (if q ∈ boundaryCubes (farCubes kind ℓ r) then π r else 0) = 0 :=
          Finset.sum_eq_zero fun r hr => if_neg fun h => hex ⟨r, hr, h⟩
        rw [hzero, mul_zero, mul_zero]
        have h1 : 0 ≤ F q * (γ * ∑ r ∈ I,
            if contourDist kind q ≤ ((r - 5 : ℕ) : WithTop ℕ) then π r else 0) :=
          mul_nonneg (hF0 q) (mul_nonneg hγ (Finset.sum_nonneg fun r _ => by
            split_ifs <;> linarith [hπ_pos r]))
        have hFmax0 : 0 ≤ Fmax := (hF0 q).trans (hFmax q)
        have h2 : (0 : ℝ) ≤ if contourDist kind q ≤ (M : WithTop ℕ) then
            Fmax * α * 1024 * (1 / 2 : ℝ) ^ M else 0 := by split_ifs <;> positivity
        linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun q _ => hpoint q
    rw [Finset.sum_add_distrib] at hsum
    have htail_eq : ∑ q : Torus d (L / s),
        (if contourDist kind q ≤ (M : WithTop ℕ) then Fmax * α * 1024 * (1 / 2 : ℝ) ^ M else 0) =
        ((Finset.univ.filter fun q : Torus d (L / s) =>
          contourDist kind q ≤ (M : WithTop ℕ)).card : ℝ) * (Fmax * α * 1024 * (1 / 2 : ℝ) ^ M) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [htail_eq] at hsum
    have hFmax0 : 0 ≤ Fmax := (hF0 0).trans (hFmax 0)
    have h3 := mul_le_mul_of_nonneg_right hJM_card
      (show 0 ≤ Fmax * α * 1024 * (1 / 2 : ℝ) ^ M by positivity)
    linarith
  have hsum_B := hsum_BE .e Bq (KB * (w : ℝ) / (s : ℝ)) (c / 8)
    (4 * (d : ℝ) * (((2 * s) ^ d : ℕ) : ℝ)) hB0 hBmax (by positivity) (by positivity)
    (by linarith)
  have hsum_E := hsum_BE .h Eq (KE / (s : ℝ)) (1 / 2)
    (((2 * s) ^ d : ℕ) : ℝ) hE0 hEmax (by positivity) (by norm_num) (by linarith)
  -- Put weighted sum inequality together and extract `r ∈ I`
  set Nr : ℕ → ℝ := fun r =>
    ((boundaryCubes (farCubes kind .e r)).card : ℝ) +
      ((boundaryCubes (farCubes kind .h r)).card : ℝ)
  have hweighted :
      ∑ r ∈ I, π r * ((Kb * b + Kw / (w : ℝ) + Kη * (w : ℝ) * η) * ((s ^ (d - 1) : ℕ) : ℝ) * Nr r +
          (KB * (w : ℝ) / (s : ℝ)) * (∑ q ∈ boundaryCubes (farCubes kind .e r), Bq q) +
          (KE / (s : ℝ)) * (∑ q ∈ boundaryCubes (farCubes kind .h r), Eq q) +
          4 * C51 * ((2 ^ d : ℕ) : ℝ) * ((M : ℝ) ^ d) * (s : ℝ) * η *
            ((s ^ (d - 1) : ℕ) : ℝ) * Pay) ≤
      ∑ r ∈ I, π r * ((c / 8) * (∑ q ∈ Finset.univ.filter (fun q : Torus d (L / s) =>
            contourDist kind q ≤ ((r - 5 : ℕ) : WithTop ℕ)), Bq q) +
          (1 / 2) * (∑ q ∈ Finset.univ.filter (fun q : Torus d (L / s) =>
            contourDist kind q ≤ ((r - 5 : ℕ) : WithTop ℕ)), Eq q) +
          δ * ((s ^ (d - 1) : ℕ) : ℝ) * Pay) := by
    simp only [mul_add, Finset.sum_add_distrib]
    have hconst1 : ∑ r ∈ I, π r * ((Kb * b + Kw / (w : ℝ) + Kη * (w : ℝ) * η) *
        ((s ^ (d - 1) : ℕ) : ℝ) * Nr r) ≤
        Wtot * (2048 * C51 * S_d * (Kb * b + Kw / (w : ℝ) + Kη * (w : ℝ) * η)) *
          ((s ^ (d - 1) : ℕ) : ℝ) * Pay := by
      have hfactor : ∑ r ∈ I, π r * ((Kb * b + Kw / (w : ℝ) + Kη * (w : ℝ) * η) *
          ((s ^ (d - 1) : ℕ) : ℝ) * Nr r) =
          ((Kb * b + Kw / (w : ℝ) + Kη * (w : ℝ) * η) * ((s ^ (d - 1) : ℕ) : ℝ)) *
          ∑ r ∈ I, π r * Nr r := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [hfactor]
      have h1 := mul_le_mul_of_nonneg_left hsum_n (show 0 ≤ (Kb * b + Kw / (w : ℝ) +
        Kη * (w : ℝ) * η) * ((s ^ (d - 1) : ℕ) : ℝ) by positivity)
      have h2 : (Kb * b + Kw / (w : ℝ) + Kη * (w : ℝ) * η) * ((s ^ (d - 1) : ℕ) : ℝ) *
          (2 * C51 * S_d * Pay) * 1 ≤
          (Kb * b + Kw / (w : ℝ) + Kη * (w : ℝ) * η) * ((s ^ (d - 1) : ℕ) : ℝ) *
          (2 * C51 * S_d * Pay) * (1024 * Wtot) :=
        mul_le_mul_of_nonneg_left hWtot_inv (by positivity)
      linarith
    have hconst2 : ∑ r ∈ I, π r * (4 * C51 * ((2 ^ d : ℕ) : ℝ) * ((M : ℝ) ^ d) * (s : ℝ) * η *
          ((s ^ (d - 1) : ℕ) : ℝ) * Pay) =
        Wtot * (4 * C51 * ((2 ^ d : ℕ) : ℝ) * ((M : ℝ) ^ d) * (s : ℝ) * η) *
          ((s ^ (d - 1) : ℕ) : ℝ) * Pay := by
      rw [← Finset.sum_mul]; dsimp only [Wtot]; ring
    have hconst3 : ∑ r ∈ I, π r * (δ * ((s ^ (d - 1) : ℕ) : ℝ) * Pay) =
        Wtot * δ * ((s ^ (d - 1) : ℕ) : ℝ) * Pay := by
      rw [← Finset.sum_mul]; dsimp only [Wtot]; ring
    have htail_B : C51 * ((M : ℝ) ^ d) * Pay * (4 * (d : ℝ) * (((2 * s) ^ d : ℕ) : ℝ)) *
        (KB * (w : ℝ) / (s : ℝ)) * 1024 * (1 / 2 : ℝ) ^ M ≤
        Wtot * (1024 * 4096 * (d : ℝ) * ((2 ^ d : ℕ) : ℝ) * C51 * KB * (w : ℝ) *
          ((M : ℝ) ^ d) * (1 / 2 : ℝ) ^ M) * ((s ^ (d - 1) : ℕ) : ℝ) * Pay := by
      have eq1 : C51 * ((M : ℝ) ^ d) * Pay * (4 * (d : ℝ) * (((2 * s) ^ d : ℕ) : ℝ)) *
          (KB * (w : ℝ) / (s : ℝ)) * 1024 * (1 / 2 : ℝ) ^ M =
          (4096 * (d : ℝ) * ((2 ^ d : ℕ) : ℝ) * C51 * KB * (w : ℝ) *
            ((M : ℝ) ^ d) * (1 / 2 : ℝ) ^ M) * ((s ^ (d - 1) : ℕ) : ℝ) * Pay := by
        calc _ = C51 * ((M : ℝ) ^ d) * Pay * (4 * (d : ℝ) * ((((2 * s) ^ d : ℕ) : ℝ) / (s : ℝ))) *
              (KB * (w : ℝ)) * 1024 * (1 / 2 : ℝ) ^ M := by ring
          _ = _ := by rw [h2sd_div]; ring
      rw [eq1]
      have h1 := mul_le_mul_of_nonneg_left hWtot_inv (show 0 ≤ (4096 * (d : ℝ) * ((2 ^ d : ℕ) : ℝ) *
        C51 * KB * (w : ℝ) * ((M : ℝ) ^ d) * (1 / 2 : ℝ) ^ M) * ((s ^ (d - 1) : ℕ) : ℝ) * Pay by
        positivity)
      linarith
    have htail_E : C51 * ((M : ℝ) ^ d) * Pay * (((2 * s) ^ d : ℕ) : ℝ) *
        (KE / (s : ℝ)) * 1024 * (1 / 2 : ℝ) ^ M ≤
        Wtot * (1024 * 1024 * ((2 ^ d : ℕ) : ℝ) * C51 * KE *
          ((M : ℝ) ^ d) * (1 / 2 : ℝ) ^ M) * ((s ^ (d - 1) : ℕ) : ℝ) * Pay := by
      have eq1 : C51 * ((M : ℝ) ^ d) * Pay * (((2 * s) ^ d : ℕ) : ℝ) *
          (KE / (s : ℝ)) * 1024 * (1 / 2 : ℝ) ^ M =
          (1024 * ((2 ^ d : ℕ) : ℝ) * C51 * KE *
            ((M : ℝ) ^ d) * (1 / 2 : ℝ) ^ M) * ((s ^ (d - 1) : ℕ) : ℝ) * Pay := by
        calc _ = C51 * ((M : ℝ) ^ d) * Pay * ((((2 * s) ^ d : ℕ) : ℝ) / (s : ℝ)) *
              KE * 1024 * (1 / 2 : ℝ) ^ M := by ring
          _ = _ := by rw [h2sd_div]; ring
      rw [eq1]
      have h1 := mul_le_mul_of_nonneg_left hWtot_inv (show 0 ≤ (1024 * ((2 ^ d : ℕ) : ℝ) *
        C51 * KE * ((M : ℝ) ^ d) * (1 / 2 : ℝ) ^ M) * ((s ^ (d - 1) : ℕ) : ℝ) * Pay by
        positivity)
      linarith
    have hsum_4 : 2048 * C51 * S_d * (Kb * b + Kw / (w : ℝ) + Kη * (w : ℝ) * η) +
        4 * C51 * ((2 ^ d : ℕ) : ℝ) * ((M : ℝ) ^ d) * (s : ℝ) * η +
        1024 * 4096 * (d : ℝ) * ((2 ^ d : ℕ) : ℝ) * C51 * KB * (w : ℝ) *
          ((M : ℝ) ^ d) * (1 / 2 : ℝ) ^ M +
        1024 * 1024 * ((2 ^ d : ℕ) : ℝ) * C51 * KE *
          ((M : ℝ) ^ d) * (1 / 2 : ℝ) ^ M ≤ δ := by
      have hexp : 2048 * C51 * S_d * (Kb * b + Kw / (w : ℝ) + Kη * (w : ℝ) * η) +
          4 * C51 * ((2 ^ d : ℕ) : ℝ) * ((M : ℝ) ^ d) * (s : ℝ) * η +
          1024 * 4096 * (d : ℝ) * ((2 ^ d : ℕ) : ℝ) * C51 * KB * (w : ℝ) *
            ((M : ℝ) ^ d) * (1 / 2 : ℝ) ^ M +
          1024 * 1024 * ((2 ^ d : ℕ) : ℝ) * C51 * KE *
            ((M : ℝ) ^ d) * (1 / 2 : ℝ) ^ M =
          2048 * C51 * S_d * Kb * b + 2048 * C51 * S_d * Kw / (w : ℝ) +
          (1024 * 4096 * (d : ℝ) * ((2 ^ d : ℕ) : ℝ) * C51 * KB * (w : ℝ) +
            1024 * 1024 * ((2 ^ d : ℕ) : ℝ) * C51 * KE) * ((M : ℝ) ^ d) * (1 / 2 : ℝ) ^ M +
          (2048 * C51 * S_d * Kη * (w : ℝ) +
            4 * C51 * ((2 ^ d : ℕ) : ℝ) * ((M : ℝ) ^ d) * (s : ℝ)) * η := by ring
      rw [hexp]
      linarith [hpar_b, hpar_w, hpar_M, hpar_η]
    have hcoeff := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum_4 (by linarith : 0 ≤ Wtot))
      (show 0 ≤ ((s ^ (d - 1) : ℕ) : ℝ) * Pay by positivity)
    rw [hconst2, hconst3]
    linarith
  obtain ⟨r, hrI, hr_le⟩ := Finset.exists_le_of_sum_le hIne hweighted
  exact ⟨r, hrI, le_of_mul_le_mul_left hr_le (hπ_pos r)⟩

/-- **Open part of Proposition 6.1** (choice of the regions, Steps 2, 3 and 5 of Section 6).
    There are a cutoff `φ` (a translate of the cutoff of the `E`-cubes at distance `> r` from the
    contour), a heavy region `A` (a translate of the `H`-cubes at distance `> r`) and the
    remaining cutoff `ψ`, such that the regional functionals have the price `φ_e` per volume and
    the surface terms pay for all errors. -/
private theorem leaf_region_choice (d : ℕ) (hd : 2 ≤ d) (K : Set ℝ)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ)))
    (hEnt : MatrixEntropyInput d) (c : ℝ) (hc : 0 < c) :
    ∃ c₂ U₀ : ℝ, 0 < c₂ ∧ 0 < U₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ b_star : ℝ, 0 < b_star ∧ b_star ≤ 1 / 16 ∧
      ∀ (b : ℝ), 0 < b → b ≤ b_star →
        ∃ (w M s : ℕ) (η₀ : ℝ),
          1 ≤ w ∧ 20 ≤ M ∧ M + 2 ≤ s ∧ 8 * w ≤ s ∧ 0 < η₀ ∧ η₀ ≤ b / (4 * (s : ℝ)) ∧
          ∀ μ ∈ K, ∀ U : Repulsion, U.ge U₀ →
            ∀ (η : ℝ), 0 < η → η ≤ η₀ → ∀ (T : ℝ), 0 < T → T ≤ η / 8 →
              ∀ (k : ℕ) (_hk : 2 ≤ k),
                ∃ (L₀ : ℕ) (err : ℕ → ℝ),
                  3 * levelSide s k ≤ L₀ ∧ Filter.Tendsto err Filter.atTop (nhds 0) ∧
                  ∀ (L : ℕ) [NeZero L]
                    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))],
                    L₀ ≤ L → levelSide s k ∣ L →
                    ∀ (μL : ℝ),
                      |μL - freePressureZero d μ| ≤ η →
                      phiE d L U T μ μL b s = phiH d L U T μ μL b s →
                      ∀ (hk0 : 0 < k) (lam : Leaf d s k L) (f : State d L U),
                        1 ≤ payCount hk0 lam →
                        (∀ W : Finset (Torus d L), 0 < f.heavyLaw W → leafOf hk0 M b W = lam) →
                        ∀ Z : Finset (Torus d L),
                        (∀ x ∈ Z, ∃ q : Torus d (L / levelSide s 1),
                          x ∈ cubeSites L (levelSide s 1) q ∧
                          @contourDist d (L / levelSide s 1) (hgrid ⟨0, hk0⟩)
                            (leafCubeKind hk0 lam) q ≤ ((1 : ℕ) : WithTop ℕ)) →
                        ∃ (φ ψ : Torus d L → ℝ) (A : Finset (Torus d L)),
                          (∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x ∈ A, φ x = 0) ∧
                          (∀ x, φ x ^ 2 + indR (heavyInterior A) x + ψ x ^ 2 = 1) ∧
                          phiE d L U T μ μL b s * (∑ x : Torus d L, φ x ^ 2 + (A.card : ℝ)) +
                              c₂ * (∑ W : Finset (Torus d L), f.heavyLaw W *
                                ((Finset.univ.filter fun p : Torus d L × Torus d L =>
                                  p.1 ∉ W ∧ p.2 ∈ W ∧ torusAdj p.1 p.2 ∧
                                    p.1 ∈ Z ∧ p.2 ∈ Z).card : ℝ)) -
                              ε * ((b ^ (((d : ℝ) - 1) / (d : ℝ))) *
                                ((s ^ (d - 1) : ℕ) : ℝ) * (payCount hk0 lam : ℝ)) -
                              err L * ((L ^ d : ℕ) : ℝ) ≤
                            localFe d L U T μ μL φ f + localFh d L U T μ μL A f +
                              ∑ W : Finset (Torus d L),
                                f.heavyLaw W * restGain c μ φ ψ A W (f.dm W) -
                              (η + T * Real.log 2) *
                                (∑ x : Torus d L, ψ x ^ 2 + ((restSites φ A).card : ℝ)) := by
  obtain ⟨C41, hC41, H41⟩ := proposition_4_1 d hd K hK_comp hK_sub hEnt
  obtain ⟨C42, hC42, H42⟩ := proposition_4_2 d hd K hK_comp hK_sub hEnt
  obtain ⟨_, C51, _, hC51, H51⟩ := lemma_5_1 d hd
  obtain ⟨A_pow, hA_pow, hpow_le⟩ := pow_mul_half_pow_le d
  obtain ⟨S_d, hSd, hSd_bound⟩ := sum_weighted_pow_le d
  have hp_cont : Continuous (freePressureZero d) :=
    continuous_iff_continuousAt.mpr fun μ => ((free_band_properties d hd).2.2.2.2.1 μ).continuousAt
  obtain ⟨Mp0, hMp0⟩ := hK_comp.exists_bound_of_continuousOn hp_cont.continuousOn
  set Mp : ℝ := max Mp0 0
  have hMp_nn : 0 ≤ Mp := le_max_right _ _
  have hMp_bound : ∀ μ ∈ K, |freePressureZero d μ| ≤ Mp := fun μ hμ =>
    le_trans (by simpa [Real.norm_eq_abs] using hMp0 μ hμ) (le_max_left _ _)
  set Kb : ℝ := C41 + C41 * ((2 ^ d : ℕ) : ℝ) + ((2 ^ d : ℕ) : ℝ) +
    C42 + ((2 ^ d : ℕ) : ℝ) + 4 * (d : ℝ) * (3 * (d : ℝ) + Mp) * ((2 ^ d : ℕ) : ℝ)
  set Kw : ℝ := C41 + 16 * ((d : ℝ) ^ 2) * ((2 ^ d : ℕ) : ℝ)
  set KB : ℝ := C41 + 4 * (d : ℝ) * c
  set KE : ℝ := 12 * ((d : ℝ) ^ 2)
  have hKb_pos : 0 < Kb := by positivity
  have hKw_pos : 0 < Kw := by positivity
  have hKB_pos : 0 < KB := by positivity
  have hKE_pos : 0 < KE := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  refine ⟨c / 4, max C41 C42, by positivity, lt_of_lt_of_le hC41 (le_max_left _ _), ?_⟩
  intro ε hε
  set D0 : ℝ := 2048 * C51 * S_d
  have hD0_pos : 0 < D0 := by positivity
  set t_b : ℝ := ε / (4 * D0 * Kb)
  have ht_b_pos : 0 < t_b := by positivity
  set b_star : ℝ := min (1 / 16 : ℝ) (t_b ^ d)
  refine ⟨b_star, lt_min (by norm_num) (pow_pos ht_b_pos d), min_le_left _ _, ?_⟩
  intro b hb0 hble
  have hb1 : b ≤ 1 / 16 := hble.trans (min_le_left _ _)
  have hb_td : b ≤ t_b ^ d := hble.trans (min_le_right _ _)
  set δ : ℝ := ε * b ^ (((d : ℝ) - 1) / (d : ℝ))
  have hδ_pos : 0 < δ := mul_pos hε (Real.rpow_pos_of_pos hb0 _)
  have hpar_b : D0 * Kb * b ≤ δ / 4 := by
    have h1 : b ^ (1 / (d : ℝ)) ≤ t_b := by
      have h2 := Real.rpow_le_rpow hb0.le hb_td (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
      have h3 : (t_b ^ d) ^ (1 / (d : ℝ)) = t_b := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht_b_pos.le, mul_one_div_cancel hd_pos.ne',
          Real.rpow_one]
      rwa [h3] at h2
    have hsplit : b = b ^ (((d : ℝ) - 1) / (d : ℝ)) * b ^ (1 / (d : ℝ)) := by
      rw [← Real.rpow_add hb0]
      have hadd : ((d : ℝ) - 1) / (d : ℝ) + 1 / (d : ℝ) = 1 := by field_simp [hd_pos.ne']; ring
      rw [hadd, Real.rpow_one]
    have h2 : b ≤ b ^ (((d : ℝ) - 1) / (d : ℝ)) * t_b := by
      conv_lhs => rw [hsplit]
      exact mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hb0 _).le
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ D0 * Kb)
    refine h3.trans (le_of_eq ?_)
    dsimp only [t_b, δ]; field_simp [hD0_pos.ne', hKb_pos.ne']
  -- Choose `w ≥ 1`
  set w : ℕ := max 1 (Nat.ceil (4 * D0 * Kw / δ))
  have hw : 1 ≤ w := le_max_left _ _
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  have hpar_w : D0 * Kw / (w : ℝ) ≤ δ / 4 := by
    have h1 : 4 * D0 * Kw / δ ≤ (w : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    rw [div_le_iff₀ hw_pos]
    have h2 := mul_le_mul_of_nonneg_left h1 hδ_pos.le
    rw [mul_div_cancel₀ _ hδ_pos.ne'] at h2
    linarith
  -- Choose `M ≥ 20`
  set Ktail : ℝ := 1024 * 4096 * (d : ℝ) * ((2 ^ d : ℕ) : ℝ) * C51 * KB * (w : ℝ) +
    1024 * 1024 * ((2 ^ d : ℕ) : ℝ) * C51 * KE
  have hKtail_pos : 0 < Ktail := by positivity
  have htend : Filter.Tendsto (fun n : ℕ => (3 / 4 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hM_ev : ∃ M : ℕ, 20 ≤ M ∧ (3 / 4 : ℝ) ^ M ≤ δ / (4 * Ktail * A_pow) := by
    have hpos : 0 < δ / (4 * Ktail * A_pow) := by positivity
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend _ hpos
    refine ⟨max 20 N, le_max_left _ _, ?_⟩
    have h := hN (max 20 N) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h.le
  obtain ⟨M, hM, hM_pow⟩ := hM_ev
  have hpar_M : Ktail * ((M : ℝ) ^ d) * (1 / 2 : ℝ) ^ M ≤ δ / 4 := by
    calc Ktail * ((M : ℝ) ^ d) * (1 / 2 : ℝ) ^ M
        = Ktail * (((M : ℝ) ^ d) * (1 / 2 : ℝ) ^ M) := by ring
      _ ≤ Ktail * (A_pow * (3 / 4 : ℝ) ^ M) := mul_le_mul_of_nonneg_left (hpow_le M) hKtail_pos.le
      _ ≤ Ktail * (A_pow * (δ / (4 * Ktail * A_pow))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_pow hA_pow.le) hKtail_pos.le
      _ = δ / 4 := by field_simp [hKtail_pos.ne', hA_pow.ne']
  -- Choose `s`
  set s : ℕ := max (max (M + 2) (8 * w))
    (max (Nat.ceil (4096 * KB * (w : ℝ) / c)) (Nat.ceil (1024 * KE)))
  have hMs : M + 2 ≤ s := (le_max_left _ _).trans (le_max_left _ _)
  have hws : 8 * w ≤ s := (le_max_right _ _).trans (le_max_left _ _)
  have hs0 : 0 < s := by omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs0
  have hpar_sB : (KB * (w : ℝ) / (s : ℝ)) * 16 ≤ c / 256 := by
    have h1 : 4096 * KB * (w : ℝ) / c ≤ (s : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
    have h2 : 4096 * KB * (w : ℝ) ≤ c * (s : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    rw [div_mul_eq_mul_div, div_le_iff₀ hs_pos]
    linarith
  have hpar_sE : (KE / (s : ℝ)) * 16 ≤ 1 / 64 := by
    have h1 : 1024 * KE ≤ (s : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
    rw [div_mul_eq_mul_div, div_le_iff₀ hs_pos]
    linarith
  -- Choose `η₀`
  set Krest : ℝ := D0 * C41 * (w : ℝ) + 4 * C51 * ((2 ^ d : ℕ) : ℝ) * ((M : ℝ) ^ d) * (s : ℝ)
  have hKrest_pos : 0 < Krest := by positivity
  set η₀ : ℝ := min (b / (4 * (s : ℝ))) (δ / (4 * Krest))
  have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by positivity)
  have hη₀_le : η₀ ≤ b / (4 * (s : ℝ)) := min_le_left _ _
  refine ⟨w, M, s, η₀, hw, hM, hMs, hws, hη₀_pos, hη₀_le, ?_⟩
  intro μ hμ U hU η hη hηle T hT hTle k hk
  have hη_b4s : η ≤ b / (4 * (s : ℝ)) := hηle.trans hη₀_le
  have hsη : (s : ℝ) * η ≤ b := by
    have h1 : 4 * (s : ℝ) * η ≤ b := by
      have := mul_le_mul_of_nonneg_left hη_b4s (by positivity : (0 : ℝ) ≤ 4 * (s : ℝ))
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    nlinarith
  have hpar_η : Krest * η ≤ δ / 4 := by
    have h1 : η ≤ δ / (4 * Krest) := hηle.trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 hKrest_pos.le
    refine h2.trans (le_of_eq ?_)
    field_simp [hKrest_pos.ne']
  obtain ⟨L₁, err, hL₁, herr, H41_L⟩ := H41 μ hμ U (repulsion_ge_mono (le_max_left _ _) hU)
    b η T w s hb0 hb1 hw hws hη hη_b4s hsη hT hTle
  obtain ⟨L₂, hL₂, H42_L⟩ := H42 μ hμ U (repulsion_ge_mono (le_max_right _ _) hU)
    b η T s hb0 hb1 hs0 hη hη_b4s hsη hT hTle
  refine ⟨max (3 * levelSide s k) (max L₁ L₂), err, le_max_left _ _, herr, ?_⟩
  intro L _ hgrid hLle hdiv μL hμL hcoex hk0 lam f hpay hf Z hZ
  have : NeZero (L / s) := hgrid ⟨0, hk0⟩
  have : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
  have hL3 : 3 * levelSide s k ≤ L := (le_max_left _ _).trans hLle
  have hL1_le : L₁ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hLle
  have hL2_le : L₂ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hLle
  have hs_dvd : s ∣ L := dvd_trans (levelSide_dvd_of_le_reg s (le_refl 1) hk0) hdiv
  set kind : Torus d (L / s) → BlockLabel := leafCubeKind hk0 lam
  -- Get a witness `W₀` in the support of `f.heavyLaw` to invoke `lemma_5_1 (c)`
  have hW0 : ∃ W₀ : Finset (Torus d L), 0 < f.heavyLaw W₀ := by
    by_contra hall
    push_neg at hall
    have hzero : ∑ W : Finset (Torus d L), f.heavyLaw W = 0 :=
      Finset.sum_eq_zero fun W _ => le_antisymm (hall W) (f.heavyLaw_nonneg W)
    linarith [f.heavyLaw_sum]
  obtain ⟨W₀, hW₀⟩ := hW0
  have hcnt : ∀ r' : ℕ, 1 ≤ r' →
      ((Finset.univ.filter fun q : Torus d (L / s) =>
        contourDist kind q ≤ (r' : WithTop ℕ)).card : ℝ) ≤
        C51 * ((r' : ℝ) ^ d) * (payCount hk0 lam : ℝ) := by
    have h := (H51 b hb0 hb1 M s k L hk hM hMs hdiv hL3 W₀).2.2.2
    rwa [hf W₀ hW₀] at h
  set Bq : Torus d (L / s) → ℝ := fun q =>
    ∑ W : Finset (Torus d L), f.heavyLaw W * (bdryCardTouching W (cubeSites L s q) : ℝ)
  set Eq : Torus d (L / s) → ℝ := fun q =>
    ∑ W : Finset (Torus d L), f.heavyLaw W *
      ∑ x ∈ W, if gridCube s x = q then (f.dm W x x).re else 0
  have hB0 : ∀ q, 0 ≤ Bq q := fun q =>
    Finset.sum_nonneg fun W _ => mul_nonneg (f.heavyLaw_nonneg W) (Nat.cast_nonneg _)
  have hE0 : ∀ q, 0 ≤ Eq q := fun q =>
    Finset.sum_nonneg fun W _ => mul_nonneg (f.heavyLaw_nonneg W)
      (Finset.sum_nonneg fun x _ => by
        split_ifs
        · exact dm_diag_nonneg_reg (f.dm_admissible W).1 x
        · exact le_refl _)
  have hBmax : ∀ q, Bq q ≤ 4 * (d : ℝ) * (((2 * s) ^ d : ℕ) : ℝ) := by
    intro q
    calc Bq q ≤ ∑ W : Finset (Torus d L), f.heavyLaw W * (4 * (d : ℝ) * (((2 * s) ^ d : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left ?_ (f.heavyLaw_nonneg W)
          exact (bdryCardTouching_le W (cubeSites L s q)).trans
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_cubeSites_le_reg hs_dvd hs0 q))
              (by positivity))
      _ = 4 * (d : ℝ) * (((2 * s) ^ d : ℕ) : ℝ) := by rw [← Finset.sum_mul, f.heavyLaw_sum, one_mul]
  have hEmax : ∀ q, Eq q ≤ (((2 * s) ^ d : ℕ) : ℝ) := by
    intro q
    calc Eq q ≤ ∑ W : Finset (Torus d L), f.heavyLaw W * (((2 * s) ^ d : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left ?_ (f.heavyLaw_nonneg W)
          calc ∑ x ∈ W, (if gridCube s x = q then (f.dm W x x).re else 0)
              ≤ ∑ x : Torus d L, if gridCube s x = q then (1 : ℝ) else 0 := by
                have h1 : ∑ x ∈ W, (if gridCube s x = q then (f.dm W x x).re else 0) ≤
                    ∑ x ∈ W, if gridCube s x = q then (1 : ℝ) else 0 :=
                  Finset.sum_le_sum fun x _ => by
                    split_ifs
                    · exact dm_diag_le_one_reg (f.dm_admissible W).1 x
                    · exact le_refl _
                exact h1.trans (Finset.sum_le_univ_sum_of_nonneg fun x => by split_ifs <;> norm_num)
            _ = ((cubeSites L s q).card : ℝ) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                have hfilt : Finset.univ.filter (fun x : Torus d L => gridCube s x = q) =
                    cubeSites L s q := by
                  ext x
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cubeSites_iff_reg hs_dvd]
                rw [hfilt]
            _ ≤ (((2 * s) ^ d : ℕ) : ℝ) := Nat.cast_le.mpr (card_cubeSites_le_reg hs_dvd hs0 q)
      _ = (((2 * s) ^ d : ℕ) : ℝ) := by rw [← Finset.sum_mul, f.heavyLaw_sum, one_mul]
  obtain ⟨r, hrI, hr_good⟩ := exists_good_r hd hM hs0 hw kind Bq Eq
    hB0 hE0 hBmax hEmax hC51 hSd hc hKb_pos.le hKw_pos.le hC41.le hKB_pos.le hKE_pos.le
    hb0 hη hδ_pos (Nat.cast_nonneg _) (hSd_bound M) hcnt
    (by dsimp only [D0] at hpar_b; linarith)
    (by dsimp only [D0] at hpar_w; linarith)
    (by dsimp only [Ktail] at hpar_M; linarith)
    hpar_sB hpar_sE
    (by dsimp only [Krest, D0] at hpar_η; linarith)
  obtain ⟨hr10, hrM2⟩ := Finset.mem_Icc.mp hrI
  obtain ⟨φ, ψ, A, hψ, hφA, hcut, hfixed⟩ := fixed_r_region_choice hd hC41 hC42 hC51 hMp_nn hc
    hk hk0 hb0 hb1 hw hM hMs hws hη hT hTle hdiv hL3 μ μL (hMp_bound μ hμ) U hcoex lam f hpay
    hf Z hZ (err L)
    (fun Oc => H41_L L hL1_le hs_dvd μL hμL hcoex Oc f)
    (fun Oc => H42_L L hL2_le hs_dvd μL hμL hcoex Oc f)
    hcnt r hr10 (by omega)
  refine ⟨φ, ψ, A, hψ, hφA, hcut, ?_⟩
  dsimp only [δ] at hr_good
  have hmul_assoc : ε * (b ^ (((d : ℝ) - 1) / (d : ℝ)) * ((s ^ (d - 1) : ℕ) : ℝ) *
      (payCount hk0 lam : ℝ)) =
      ε * b ^ (((d : ℝ) - 1) / (d : ℝ)) * ((s ^ (d - 1) : ℕ) : ℝ) * (payCount hk0 lam : ℝ) := by
    ring
  rw [hmul_assoc]
  linarith

/-- **Localization bound** (Steps 1-3 and 5 of Section 6), from `freeEnergy_ge_regional` and the
    choice of the regions in `leaf_region_choice`. The free energy of a leaf with contour is at
    least `φ N` plus a fixed multiple of the mean number of boundary bonds near the contour, up
    to an arbitrarily small multiple `ε` of the payment. -/
private theorem leaf_energy_split (d : ℕ) (hd : 2 ≤ d) (K : Set ℝ)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ)))
    (hEnt : MatrixEntropyInput d) :
    ∃ c₂ U₀ : ℝ, 0 < c₂ ∧ 0 < U₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ b_star : ℝ, 0 < b_star ∧ b_star ≤ 1 / 16 ∧
      ∀ (b : ℝ), 0 < b → b ≤ b_star →
        ∃ (w M s : ℕ) (η₀ : ℝ),
          1 ≤ w ∧ 20 ≤ M ∧ M + 2 ≤ s ∧ 8 * w ≤ s ∧ 0 < η₀ ∧ η₀ ≤ b / (4 * (s : ℝ)) ∧
          ∀ μ ∈ K, ∀ U : Repulsion, U.ge U₀ →
            ∀ (η : ℝ), 0 < η → η ≤ η₀ → ∀ (T : ℝ), 0 < T → T ≤ η / 8 →
              ∀ (k : ℕ) (hk : 2 ≤ k),
                ∃ (L₀ : ℕ) (err : ℕ → ℝ),
                  3 * levelSide s k ≤ L₀ ∧ Filter.Tendsto err Filter.atTop (nhds 0) ∧
                  ∀ (L : ℕ) [NeZero L]
                    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))],
                    L₀ ≤ L → levelSide s k ∣ L →
                    ∀ (μL : ℝ),
                      |μL - freePressureZero d μ| ≤ η →
                      phiE d L U T μ μL b s = phiH d L U T μ μL b s →
                      ∀ (hk0 : 0 < k) (lam : Leaf d s k L) (f : State d L U),
                        1 ≤ payCount hk0 lam →
                        (∀ W : Finset (Torus d L), 0 < f.heavyLaw W → leafOf hk0 M b W = lam) →
                        ∀ Z : Finset (Torus d L),
                        (∀ x ∈ Z, ∃ q : Torus d (L / levelSide s 1),
                          x ∈ cubeSites L (levelSide s 1) q ∧
                          @contourDist d (L / levelSide s 1) (hgrid ⟨0, hk0⟩)
                            (leafCubeKind hk0 lam) q ≤ ((1 : ℕ) : WithTop ℕ)) →
                        phiE d L U T μ μL b s * ((L ^ d : ℕ) : ℝ) +
                            c₂ * (∑ W : Finset (Torus d L), f.heavyLaw W *
                              ((Finset.univ.filter fun p : Torus d L × Torus d L =>
                                p.1 ∉ W ∧ p.2 ∈ W ∧ torusAdj p.1 p.2 ∧
                                  p.1 ∈ Z ∧ p.2 ∈ Z).card : ℝ)) -
                            ε * ((b ^ (((d : ℝ) - 1) / (d : ℝ))) *
                              ((s ^ (d - 1) : ℕ) : ℝ) * (payCount hk0 lam : ℝ)) -
                            err L * ((L ^ d : ℕ) : ℝ) ≤
                          freeEnergyFunc d L U T μ μL f := by
  obtain ⟨c, C, U₁, hc, hC, hU₁, Hreg⟩ := freeEnergy_ge_regional d hd K hK_comp hK_sub
  obtain ⟨c₂, U₂, hc₂, hU₂, Hch⟩ := leaf_region_choice d hd K hK_comp hK_sub hEnt c hc
  refine ⟨c₂, max U₁ U₂, hc₂, lt_of_lt_of_le hU₁ (le_max_left _ _), ?_⟩
  intro ε hε
  obtain ⟨b_star, hbs0, hbs1, H⟩ := Hch ε hε
  refine ⟨b_star, hbs0, hbs1, ?_⟩
  intro b hb0 hble
  obtain ⟨w, M, s, η₀, hw, hM, hMs, hws, hη₀, hη₀b, H1⟩ := H b hb0 hble
  refine ⟨w, M, s, η₀, hw, hM, hMs, hws, hη₀, hη₀b, ?_⟩
  intro μ hμ U hU η hη hηle T hT hTle k hk
  obtain ⟨L₀, err, hL₀, herr, H2⟩ :=
    H1 μ hμ U (repulsion_ge_mono (le_max_right _ _) hU) η hη hηle T hT hTle k hk
  refine ⟨L₀, fun L => err L + C / (L : ℝ), hL₀, ?_, ?_⟩
  · have h := herr.add (tendsto_const_div_atTop_nhds_zero_nat C)
    rwa [add_zero] at h
  · intro L _ hgrid hLle hdiv μL hμL hcoex hk0 lam f hpay hf Z hZ
    have hL3 : 3 ≤ L := by
      have h : 0 < levelSide s k := levelSide_pos' (by omega) k
      omega
    obtain ⟨φ, ψ, A, hψ, hφA, hsum, h1⟩ :=
      H2 L hLle hdiv μL hμL hcoex hk0 lam f hpay hf Z hZ
    have h2 := Hreg μ hμ U (repulsion_ge_mono (le_max_left _ _) hU) L hL3 T η b s hT hη hb0.le
      μL hμL hcoex f φ ψ A hψ hφA hsum
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have h3 : C / (L : ℝ) * ((L ^ d : ℕ) : ℝ) = C * ((L ^ (d - 1) : ℕ) : ℝ) := by
      have e : L ^ d = L ^ (d - 1) * L := by
        rw [← pow_succ]
        congr 1
        omega
      rw [e, Nat.cast_mul, div_mul_eq_mul_div, div_eq_iff hLpos.ne']
      ring
    show _ - (err L + C / (L : ℝ)) * ((L ^ d : ℕ) : ℝ) ≤ _
    rw [add_mul, h3]
    rw [mul_sub, mul_sub] at h2
    rw [mul_add] at h1
    linarith

/-- Proposition 6.1 for a leaf with a nonempty contour: the localization bound and the surface
    bound together. -/
private theorem leaf_bound_of_payCount_pos (d : ℕ) (hd : 2 ≤ d) (K : Set ℝ)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ)))
    (hEnt : MatrixEntropyInput d) :
    ∃ b_star c₀ U₀ : ℝ, 0 < b_star ∧ b_star ≤ 1 / 16 ∧ 0 < c₀ ∧ 0 < U₀ ∧
      ∀ (b : ℝ), 0 < b → b ≤ b_star →
        ∃ (w M s : ℕ) (η₀ : ℝ),
          1 ≤ w ∧ 20 ≤ M ∧ M + 2 ≤ s ∧ 8 * w ≤ s ∧ 0 < η₀ ∧ η₀ ≤ b / (4 * (s : ℝ)) ∧
          ∀ μ ∈ K, ∀ U : Repulsion, U.ge U₀ →
            ∀ (η : ℝ), 0 < η → η ≤ η₀ → ∀ (T : ℝ), 0 < T → T ≤ η / 8 →
              ∀ (k : ℕ) (hk : 2 ≤ k),
                ∃ (L₀ : ℕ) (err : ℕ → ℝ),
                  3 * levelSide s k ≤ L₀ ∧ Filter.Tendsto err Filter.atTop (nhds 0) ∧
                  ∀ (L : ℕ) [NeZero L]
                    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))],
                    L₀ ≤ L → levelSide s k ∣ L →
                    ∀ (μL : ℝ),
                      |μL - freePressureZero d μ| ≤ η →
                      phiE d L U T μ μL b s = phiH d L U T μ μL b s →
                      ∀ (hk0 : 0 < k) (lam : Leaf d s k L) (f : State d L U),
                        1 ≤ payCount hk0 lam →
                        (∀ W : Finset (Torus d L), 0 < f.heavyLaw W → leafOf hk0 M b W = lam) →
                        phiE d L U T μ μL b s * ((L ^ d : ℕ) : ℝ) +
                            c₀ * (b ^ (((d : ℝ) - 1) / (d : ℝ))) *
                              ((s ^ (d - 1) : ℕ) : ℝ) * (payCount hk0 lam : ℝ) -
                            err L * ((L ^ d : ℕ) : ℝ) ≤
                          freeEnergyFunc d L U T μ μL f := by
  obtain ⟨c₁, hc₁, Hsurf⟩ := leaf_surface_bound d hd
  obtain ⟨c₂, U₀, hc₂, hU₀, Hsplit⟩ := leaf_energy_split d hd K hK_comp hK_sub hEnt
  have hc12 : 0 < c₁ * c₂ / 2 := half_pos (mul_pos hc₁ hc₂)
  obtain ⟨b_star, hbs0, hbs1, H⟩ := Hsplit (c₁ * c₂ / 2) hc12
  refine ⟨b_star, c₁ * c₂ / 2, U₀, hbs0, hbs1, hc12, hU₀, ?_⟩
  intro b hb0 hble
  obtain ⟨w, M, s, η₀, hw, hM, hMs, hws, hη₀, hη₀b, H1⟩ := H b hb0 hble
  refine ⟨w, M, s, η₀, hw, hM, hMs, hws, hη₀, hη₀b, ?_⟩
  intro μ hμ U hU η hη hηle T hT hTle k hk
  obtain ⟨L₀, err, hL₀, herr, H2⟩ := H1 μ hμ U hU η hη hηle T hT hTle k hk
  refine ⟨L₀, err, hL₀, herr, ?_⟩
  intro L _ hgrid hLle hdiv μL hμL hcoex hk0 lam f hpay hf
  obtain ⟨Z, hZ, hsurf⟩ := Hsurf b hb0 (hble.trans hbs1) M s k L hk hM hMs hdiv
    (hL₀.trans hLle) hk0 lam
  have h1 := H2 L hLle hdiv μL hμL hcoex hk0 lam f hpay hf Z hZ
  have h2 : ∑ W : Finset (Torus d L), f.heavyLaw W *
      (c₁ * (b ^ (((d : ℝ) - 1) / (d : ℝ))) * ((s ^ (d - 1) : ℕ) : ℝ) *
        (payCount hk0 lam : ℝ)) ≤
      ∑ W : Finset (Torus d L), f.heavyLaw W *
        ((Finset.univ.filter fun p : Torus d L × Torus d L =>
          p.1 ∉ W ∧ p.2 ∈ W ∧ torusAdj p.1 p.2 ∧ p.1 ∈ Z ∧ p.2 ∈ Z).card : ℝ) := by
    refine Finset.sum_le_sum fun W _ => ?_
    rcases (f.heavyLaw_nonneg W).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hsurf W (hf W hpos)) hpos.le
  rw [← Finset.sum_mul, f.heavyLaw_sum, one_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hc₂.le
  refine le_trans ?_ h1
  refine sub_le_sub_right ?_ _
  rw [add_sub_assoc]
  refine add_le_add (le_refl _) (le_sub_iff_add_le.mpr (le_trans (le_of_eq ?_) h3))
  ring

/-- **Proposition 6.1 (Free energy of a leaf).** Given `MatrixEntropyInput d`, `d ≥ 2`, compact
    `K ⊆ (-2d, 2d)`, there exist `b_*, c₀, U₀ > 0` depending only on `d, K`, and for every
    `0 < b ≤ b_*` there exist `w, M, s, η₀` depending only on `d, K, b`, such that for `μ ∈ K`,
    `U ≥ U₀`, `0 < η ≤ η₀`, `0 < T ≤ η/8`, every `k ≥ 2`, there exist `L₀` and `err(L) → 0`
    uniform in `λ` and `f`, giving `F^{μ_L}(f) ≥ φ N + K_pay Pay(λ) - err(L) N` with
    `K_pay = c₀ b^{(d-1)/d} s^{d-1}`. -/
theorem proposition_6_1 (d : ℕ) (hd : 2 ≤ d) (K : Set ℝ) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ)))
    (hEnt : MatrixEntropyInput d) :
    ∃ b_star c₀ U₀ : ℝ, 0 < b_star ∧ b_star ≤ 1 / 16 ∧ 0 < c₀ ∧ 0 < U₀ ∧
      ∀ (b : ℝ), 0 < b → b ≤ b_star →
        ∃ (w M s : ℕ) (η₀ : ℝ),
          1 ≤ w ∧ 20 ≤ M ∧ M + 2 ≤ s ∧ 8 * w ≤ s ∧ 0 < η₀ ∧ η₀ ≤ b / (4 * (s : ℝ)) ∧
          ∀ μ ∈ K, ∀ U : Repulsion, U.ge U₀ →
            ∀ (η : ℝ), 0 < η → η ≤ η₀ → ∀ (T : ℝ), 0 < T → T ≤ η / 8 →
              ∀ (k : ℕ) (hk : 2 ≤ k),
                ∃ (L₀ : ℕ) (err : ℕ → ℝ),
                  3 * levelSide s k ≤ L₀ ∧ Filter.Tendsto err Filter.atTop (nhds 0) ∧
                  ∀ (L : ℕ) [NeZero L]
                    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))],
                    L₀ ≤ L → levelSide s k ∣ L →
                    ∀ (μL : ℝ),
                      |μL - freePressureZero d μ| ≤ η →
                      phiE d L U T μ μL b s = phiH d L U T μ μL b s →
                      have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
                      ∀ (lam : Leaf d s k L) (f : State d L U),
                        (∀ W : Finset (Torus d L), 0 < f.heavyLaw W → leafOf hk0 M b W = lam) →
                        phiE d L U T μ μL b s * ((L ^ d : ℕ) : ℝ) +
                            c₀ * (b ^ (((d : ℝ) - 1) / (d : ℝ))) *
                              ((s ^ (d - 1) : ℕ) : ℝ) * (payCount hk0 lam : ℝ) -
                            err L * ((L ^ d : ℕ) : ℝ) ≤
                          freeEnergyFunc d L U T μ μL f := by
  obtain ⟨b_star, c₀, U₀, hb0, hb1, hc₀, hU₀, H⟩ :=
    leaf_bound_of_payCount_pos d hd K hK_comp hK_sub hEnt
  refine ⟨b_star, c₀, U₀, hb0, hb1, hc₀, hU₀, ?_⟩
  intro b hbpos hble
  obtain ⟨w, M, s, η₀, hw, hM, hMs, hws, hη₀, hη₀b, H1⟩ := H b hbpos hble
  refine ⟨w, M, s, η₀, hw, hM, hMs, hws, hη₀, hη₀b, ?_⟩
  intro μ hμ U hU η hη hηle T hT hTle k hk
  obtain ⟨L₀, err, hL₀, herr, H2⟩ := H1 μ hμ U hU η hη hηle T hT hTle k hk
  refine ⟨L₀, fun L => |err L|, hL₀, ?_, ?_⟩
  · have h := herr.abs
    rwa [abs_zero] at h
  · intro L _ hgrid hLle hdiv μL hμL hcoex hk0 lam f hf
    have hN : (0 : ℝ) ≤ ((L ^ d : ℕ) : ℝ) := Nat.cast_nonneg _
    have herr0 : 0 ≤ |err L| * ((L ^ d : ℕ) : ℝ) := mul_nonneg (abs_nonneg _) hN
    rcases Nat.eq_zero_or_pos (payCount hk0 lam) with hpay | hpay
    · have h1 := leaf_bound_of_payCount_zero d hd hk hM hMs hdiv (hL₀.trans hLle) b hbpos
        (hble.trans hb1) U T hT μ μL hcoex hk0 lam hpay f hf
      show _ - |err L| * ((L ^ d : ℕ) : ℝ) ≤ _
      rw [hpay, Nat.cast_zero, mul_zero, add_zero]
      linarith
    · have h1 := H2 L hLle hdiv μL hμL hcoex hk0 lam f hpay hf
      have h2 : err L * ((L ^ d : ℕ) : ℝ) ≤ |err L| * ((L ^ d : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hN
      show _ - |err L| * ((L ^ d : ℕ) : ℝ) ≤ _
      linarith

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
                    -finitePressure d (Lseq n) U T μ (μseq n) := by
  obtain ⟨b_star, c₀, U₁, hbs0, hbs1, hc₀, hU₁, H61⟩ :=
    proposition_6_1 d hd K hK_comp hK_sub hEnt
  obtain ⟨C, hC, H31⟩ := lemma_3_1 d hd K hK_comp hK_sub
  refine ⟨b_star, max U₁ C, hbs0, hbs1, lt_of_lt_of_le hU₁ (le_max_left _ _), ?_⟩
  intro b hb0 hble
  have hb16 : b ≤ 1 / 16 := hble.trans hbs1
  obtain ⟨w, M, s, η₁, _, hM, hMs, _, hη₁, hη₁b, H61b⟩ := H61 b hb0 hble
  obtain ⟨β₀, δ, hβ₀, _, hδ, H71⟩ := proposition_7_1 d hd b hb0 hb16 M s hM hMs
  have hs0 : 0 < s := by omega
  obtain ⟨Kp, hKp⟩ : ∃ Kp : ℝ,
      Kp = c₀ * (b ^ (((d : ℝ) - 1) / (d : ℝ))) * ((s ^ (d - 1) : ℕ) : ℝ) := ⟨_, rfl⟩
  have hsd : (0 : ℝ) < ((s ^ (d - 1) : ℕ) : ℝ) := by
    have h : 0 < s ^ (d - 1) := Nat.pow_pos hs0
    exact_mod_cast h
  have hKp0 : 0 < Kp := by
    rw [hKp]
    exact mul_pos (mul_pos hc₀ (Real.rpow_pos_of_pos hb0 _)) hsd
  refine ⟨s, min η₁ (8 * (Kp / β₀)), hs0, lt_min hη₁ (by positivity),
    (min_le_left _ _).trans hη₁b, ?_⟩
  intro η hη hηle μ hμ U hU T hT hTle
  have hη1 : η ≤ η₁ := hηle.trans (min_le_left _ _)
  have hη2 : η ≤ 8 * (Kp / β₀) := hηle.trans (min_le_right _ _)
  have hU1 : U.ge U₁ := repulsion_ge_mono (le_max_left _ _) hU
  have hU2 : U.ge C := repulsion_ge_mono (le_max_right _ _) hU
  have hβ : β₀ ≤ Kp / T := by
    have h1 : T ≤ Kp / β₀ := by linarith
    rw [le_div_iff₀ hβ₀] at h1
    rw [le_div_iff₀ hT]
    linarith [mul_comm T β₀]
  obtain ⟨L31, hL31, H31b⟩ := H31 b hb0 hb16 s hs0 η hη (hη1.trans hη₁b)
  -- one volume for each `n`, with level number `n + 2`
  have key : ∀ n : ℕ, ∃ (L : ℕ) (hL3 : 3 ≤ L) (μL : ℝ), n ≤ L ∧
      (letI : NeZero L := neZeroOfThreeLe hL3;
        (|μL - freePressureZero d μ| ≤ η ∧
        phiE d L U T μ μL b s = phiH d L U T μ μL b s ∧
        phiE d L U T μ μL b s -
            (1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) + T * δ (n + 2) (Kp / T)) ≤
          -finitePressure d L U T μ μL)) := by
    intro n
    obtain ⟨k, hkn⟩ : ∃ k : ℕ, k = n + 2 := ⟨_, rfl⟩
    rw [← hkn]
    have hk : 2 ≤ k := by omega
    have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
    have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨L₀, err, hL₀, herr, H61c⟩ := H61b μ hμ U hU1 η hη hη1 T hT hTle k hk
    obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.mp (herr.eventually_lt_const hr)
    obtain ⟨L₂, hL₂⟩ := exists_nat_ge (T * Real.log 2 * ((n : ℝ) + 1))
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = L₀ + L₁ + L₂ + L31 + n + 3 := ⟨_, rfl⟩
    have hl0 : 0 < levelSide s k := levelSide_pos' hs0 k
    obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = levelSide s k * m := ⟨_, rfl⟩
    have hLm : m ≤ L := by
      rw [hLdef]
      exact Nat.le_mul_of_pos_left m hl0
    have hdiv : levelSide s k ∣ L := ⟨m, hLdef⟩
    have hL3 : 3 ≤ L := by omega
    have h3L : 3 * levelSide s k ≤ L := by omega
    letI instL : NeZero L := neZeroOfThreeLe hL3
    haveI hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1)) := by
      intro j
      refine ⟨(Nat.div_pos ?_ (levelSide_pos' hs0 _)).ne'⟩
      have h1 : levelSide s (j.val + 1) ≤ levelSide s k := levelSide_mono' hs0 j.isLt
      omega
    obtain ⟨μL, hμL, hcoex, _⟩ := H31b μ hμ U hU2 T hT hTle L (by omega)
    refine ⟨L, hL3, μL, by omega, hμL, hcoex, ?_⟩
    have h61 : ∀ (lam : Leaf d s k L) (f : State d L U),
        (∀ W : Finset (Torus d L), 0 < f.heavyLaw W → leafOf hk0 M b W = lam) →
        (phiE d L U T μ μL b s * ((L ^ d : ℕ) : ℝ) - err L * ((L ^ d : ℕ) : ℝ)) +
          Kp * (payCount hk0 lam : ℝ) ≤ freeEnergyFunc d L U T μ μL f := by
      intro lam f hf
      have hle0 : L₀ ≤ L := by omega
      have h : phiE d L U T μ μL b s * ((L ^ d : ℕ) : ℝ) + Kp * (payCount hk0 lam : ℝ) -
          err L * ((L ^ d : ℕ) : ℝ) ≤ freeEnergyFunc d L U T μ μL f := by
        rw [hKp]
        exact H61c L hle0 hdiv μL hμL hcoex lam f hf
      linarith
    have h71 := H71 (Kp / T) hβ k hk L hdiv h3L
    have hP := pressure_of_leaf_bounds hk0 hL3 U T hT μ μL b M
      (phiE d L U T μ μL b s * ((L ^ d : ℕ) : ℝ) - err L * ((L ^ d : ℕ) : ℝ)) Kp
      (Real.log 2 + δ k (Kp / T) * ((L ^ d : ℕ) : ℝ)) h61 h71
    have hN : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := volume_pos
    have he : err L * ((L ^ d : ℕ) : ℝ) ≤ 1 / ((n : ℝ) + 1) * ((L ^ d : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (hL₁ L (by omega)).le hN.le
    have hlog : T * Real.log 2 ≤ 1 / ((n : ℝ) + 1) * ((L ^ d : ℕ) : ℝ) := by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [one_div_mul_eq_div, le_div_iff₀ hn1]
      refine hL₂.trans ?_
      have h1 : L ≤ L ^ d := Nat.le_self_pow (by omega) L
      have h2 : L₂ ≤ L ^ d := le_trans (by omega) h1
      exact_mod_cast h2
    refine le_of_mul_le_mul_right ?_ hN
    have hexpand : (phiE d L U T μ μL b s -
          (1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) + T * δ k (Kp / T))) * ((L ^ d : ℕ) : ℝ) =
        phiE d L U T μ μL b s * ((L ^ d : ℕ) : ℝ) -
          1 / ((n : ℝ) + 1) * ((L ^ d : ℕ) : ℝ) - 1 / ((n : ℝ) + 1) * ((L ^ d : ℕ) : ℝ) -
          T * (δ k (Kp / T) * ((L ^ d : ℕ) : ℝ)) := by ring
    refine hexpand.le.trans ?_
    rw [mul_add] at hP
    linarith
  choose Lseq hL3 μseq hge hprop using key
  refine ⟨Lseq, hL3, μseq,
    fun n => 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) + T * δ (n + 2) (Kp / T), ?_, ?_, ?_⟩
  · exact Filter.tendsto_atTop_mono hge Filter.tendsto_id
  · have h1 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Filter.Tendsto (fun k : ℕ => δ k (Kp / T)) Filter.atTop (nhds 0) := by
      have h3 := (hδ (Kp / T) hβ).abs
      rw [abs_zero] at h3
      refine squeeze_zero_norm (fun k => ?_) h3
      rw [Real.norm_eq_abs, abs_mul]
      refine le_mul_of_one_le_left (abs_nonneg _) ?_
      rw [Nat.abs_cast]
      have h4 : 1 ≤ (levelSide s k) ^ d := Nat.pow_pos (levelSide_pos' hs0 k)
      exact_mod_cast h4
    have h5 := (h2.comp (Filter.tendsto_add_atTop_nat 2)).const_mul T
    have h6 := (h1.add h1).add h5
    have h7 : (0 : ℝ) + 0 + T * 0 = 0 := by ring
    rw [h7] at h6
    exact h6
  · intro n
    exact hprop n


-- BEGIN LEMMA 3.3 HELPERS

private lemma lem33_torusAdj_symm {d L : ℕ} {x y : Torus d L} (h : torusAdj x y) :
    torusAdj y x := by
  rcases h with ⟨j, hne, hdir⟩
  exact ⟨j, fun i hi => (hne i hi).symm, hdir.symm⟩

private lemma lem33_torusAdj_card_le {d L : ℕ} [NeZero L] (x : Torus d L) :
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
    _ ≤ ∑ _j : Fin d, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
    _ = 2 * d := by simp [mul_comm]

private lemma lem33_posSemidef_diag_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℂ} (hΓ : Γ.PosSemidef) (x : ι) :
    0 ≤ (Γ x x).re := by
  have h := hΓ.re_dotProduct_nonneg (Pi.single x (1 : ℂ))
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h

private lemma lem33_isOneParticleDM_diag_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℂ} (hΓ : IsOneParticleDM Γ) (x : ι) :
    0 ≤ (Γ x x).re ∧ (Γ x x).re ≤ 1 := by
  refine ⟨lem33_posSemidef_diag_re_nonneg hΓ.1 x, ?_⟩
  have h1 := lem33_posSemidef_diag_re_nonneg hΓ.2 x
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h1
  linarith

private lemma lem33_posSemidef_quad_re {ι : Type*} [Fintype ι] [DecidableEq ι]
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
    zero_mul, sub_zero, mul_zero, add_zero, hxy] at hq'
  linarith [sq a, sq b]

private lemma lem33_projMatrix_isHermitian {ι : Type*} [DecidableEq ι] (B : Finset ι) :
    (projMatrix B).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, projMatrix, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; by_cases hy : y ∈ B <;> simp [hy]
  · have h' : x ≠ y := Ne.symm h
    simp [h, h']

private lemma lem33_projMatrix_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Finset ι) :
    projMatrix B * projMatrix B = projMatrix B := by
  ext x y
  simp only [projMatrix, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; by_cases hx : x ∈ B <;> simp [hx]
  · simp [h]

private lemma lem33_binEnt_le_log_two {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    binEnt u ≤ Real.log 2 := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  by_cases h0 : u = 0
  · subst h0; simp [binEnt, hlog2]
  by_cases h1 : u = 1
  · subst h1; simp [binEnt, hlog2]
  have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm h0)
  have h1u_pos : 0 < 1 - u := sub_pos.mpr (lt_of_le_of_ne hu1 h1)
  have hA := Real.log_le_sub_one_of_pos (show 0 < (2 * u)⁻¹ by positivity)
  have hB := Real.log_le_sub_one_of_pos (show 0 < (2 * (1 - u))⁻¹ by positivity)
  rw [Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt hu_pos)] at hA
  rw [Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt h1u_pos)] at hB
  have hA' : u * (-(Real.log 2 + Real.log u)) ≤ u * ((2 * u)⁻¹ - 1) :=
    mul_le_mul_of_nonneg_left hA (le_of_lt hu_pos)
  have hB' : (1 - u) * (-(Real.log 2 + Real.log (1 - u))) ≤ (1 - u) * ((2 * (1 - u))⁻¹ - 1) :=
    mul_le_mul_of_nonneg_left hB (le_of_lt h1u_pos)
  have hAu : u * ((2 * u)⁻¹ - 1) = 1 / 2 - u := by field_simp [ne_of_gt hu_pos]
  have hBu : (1 - u) * ((2 * (1 - u))⁻¹ - 1) = 1 / 2 - (1 - u) := by
    field_simp [ne_of_gt h1u_pos]
  rw [hAu] at hA'
  rw [hBu] at hB'
  unfold binEnt
  linarith

private lemma lem33_trBinEnt_le_card_log_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : IsOneParticleDM M) :
    trBinEnt M ≤ (Fintype.card ι : ℝ) * Real.log 2 := by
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
      have heq : Vᴴ * (1 - M) * V =
          Matrix.diagonal (fun k => ((1 - hHerm.eigenvalues k : ℝ) : ℂ)) := by
        rw [h1M]
        calc Vᴴ * (V * Matrix.diagonal (fun k => ((1 - hHerm.eigenvalues k : ℝ) : ℂ)) * Vᴴ) * V
            = (Vᴴ * V) * Matrix.diagonal (fun k => ((1 - hHerm.eigenvalues k : ℝ) : ℂ)) *
                (Vᴴ * V) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hV1, Matrix.one_mul, Matrix.mul_one]
      rwa [heq] at hconj
    have hj := lem33_posSemidef_diag_re_nonneg hD_psd j
    simp only [Matrix.diagonal_apply_eq, Complex.ofReal_re] at hj
    linarith
  have htr : trBinEnt M = ∑ j : ι, binEnt (hHerm.eigenvalues j) := by
    unfold trBinEnt opBinEnt
    rw [hHerm.cfc_eq]
    change ((V * Matrix.diagonal (fun j => (binEnt (hHerm.eigenvalues j) : ℂ)) * Vᴴ).trace).re = _
    rw [Matrix.trace_mul_cycle, hV1, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => Complex.ofReal_re _
  rw [htr]
  calc ∑ j : ι, binEnt (hHerm.eigenvalues j)
      ≤ ∑ _j : ι, Real.log 2 :=
        Finset.sum_le_sum fun j _ => lem33_binEnt_le_log_two (hev0 j) (hev1 j)
    _ = (Fintype.card ι : ℝ) * Real.log 2 := by simp

private lemma lem33_trBinEnt_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    trBinEnt (0 : Matrix ι ι ℂ) = 0 := by
  have h0 : (0 : Matrix ι ι ℂ).IsHermitian := by simp [Matrix.IsHermitian]
  set V : Matrix ι ι ℂ := (h0.eigenvectorUnitary : Matrix ι ι ℂ)
  have hV1 : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using h0.eigenvectorUnitary.2.1
  have hspec : (0 : Matrix ι ι ℂ) = V * Matrix.diagonal (fun j => (h0.eigenvalues j : ℂ)) * Vᴴ := by
    simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      h0.spectral_theorem
  have hev : ∀ j : ι, h0.eigenvalues j = 0 := by
    intro j
    have hdiag : Matrix.diagonal (fun i => (h0.eigenvalues i : ℂ)) = 0 := by
      calc Matrix.diagonal (fun i => (h0.eigenvalues i : ℂ))
          = (Vᴴ * V) * Matrix.diagonal (fun i => (h0.eigenvalues i : ℂ)) * (Vᴴ * V) := by
            rw [hV1, Matrix.one_mul, Matrix.mul_one]
        _ = Vᴴ * (V * Matrix.diagonal (fun i => (h0.eigenvalues i : ℂ)) * Vᴴ) * V := by
            simp only [Matrix.mul_assoc]
        _ = Vᴴ * 0 * V := by rw [← hspec]
        _ = 0 := by simp
    have hjj := congr_fun (congr_fun hdiag j) j
    simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply] at hjj
    exact Complex.ofReal_eq_zero.mp hjj
  unfold trBinEnt opBinEnt
  rw [h0.cfc_eq]
  change ((V * Matrix.diagonal (fun j => (binEnt (h0.eigenvalues j) : ℂ)) * Vᴴ).trace).re = 0
  rw [Matrix.trace_mul_cycle, hV1, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hev j]
  simp [binEnt]

private lemma lem33_heavyDensityFinite_mem {d L : ℕ} [NeZero L] {U : Repulsion}
    (f : State d L U) :
    heavyDensityFinite f ∈ Set.Icc (0 : ℝ) 1 := by
  have hN_pos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos L) d)
  have hcard : (Fintype.card (Torus d L) : ℝ) = ((L ^ d : ℕ) : ℝ) := by
    simp [Fintype.card_pi, ZMod.card]
  unfold heavyDensityFinite
  constructor
  · exact div_nonneg
      (Finset.sum_nonneg fun W _ => mul_nonneg (f.heavyLaw_nonneg W) (Nat.cast_nonneg _))
      (le_of_lt hN_pos)
  · rw [div_le_one hN_pos]
    calc ∑ W : Finset (Torus d L), f.heavyLaw W * (W.card : ℝ)
        ≤ ∑ W : Finset (Torus d L), f.heavyLaw W * ((L ^ d : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left ?_ (f.heavyLaw_nonneg W)
          rw [← hcard]
          exact_mod_cast Finset.card_le_univ W
      _ = (∑ W : Finset (Torus d L), f.heavyLaw W) * ((L ^ d : ℕ) : ℝ) :=
          (Finset.sum_mul ..).symm
      _ = ((L ^ d : ℕ) : ℝ) := by rw [f.heavyLaw_sum, one_mul]

private lemma lem33_admissibleDM_zero {d L : ℕ} [NeZero L] (U : Repulsion)
    (W : Finset (Torus d L)) :
    AdmissibleDM U W (0 : Matrix (Torus d L) (Torus d L) ℂ) := by
  refine ⟨⟨Matrix.PosSemidef.zero, ?_⟩, fun _ _ _ _ => rfl⟩
  rw [sub_zero]
  exact Matrix.PosSemidef.one

/-- Discrete Fourier unitary matrix on `Torus d L`. -/
private noncomputable def lem33_fourierMatrix (d L : ℕ) [NeZero L] :
    Matrix (Torus d L) (Torus d L) ℂ :=
  fun x k =>
    (((L ^ d : ℕ) : ℝ).sqrt⁻¹ : ℂ) *
      Complex.exp (Complex.I * ∑ j : Fin d, ((torusMom L k j * ((x j).val : ℝ) : ℝ) : ℂ))

private lemma lem33_zmod_fourier_sum {L : ℕ} [NeZero L] (m : ZMod L) :
    ∑ a : ZMod L, Complex.exp (Complex.I *
        ((2 * Real.pi / (L : ℝ) * ((a.val : ℝ) * (m.val : ℝ)) : ℝ) : ℂ)) =
      if m = 0 then (L : ℂ) else 0 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
  let ζ : ℂ := Complex.exp (Complex.I * ((2 * Real.pi / (L : ℝ) * (m.val : ℝ) : ℝ) : ℂ))
  have hterm : ∀ a : ZMod L,
      Complex.exp (Complex.I *
        ((2 * Real.pi / (L : ℝ) * ((a.val : ℝ) * (m.val : ℝ)) : ℝ) : ℂ)) =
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
        have hmul : ((2 * Real.pi / (L : ℝ) * (m.val : ℝ) : ℝ) : ℂ) =
            ((n : ℝ) * (2 * Real.pi) : ℝ) := by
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
      have hreal : (L : ℝ) * (2 * Real.pi / (L : ℝ) * (m.val : ℝ)) =
          (m.val : ℝ) * (2 * Real.pi) := by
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

private lemma lem33_fourier_exp_mod {L : ℕ} [NeZero L] (a : ZMod L) (n : ℤ) :
    Complex.exp (Complex.I * ((2 * Real.pi / (L : ℝ) * ((a.val : ℝ) * (n : ℝ)) : ℝ) : ℂ)) =
      Complex.exp (Complex.I *
        ((2 * Real.pi / (L : ℝ) * ((a.val : ℝ) * (((n : ZMod L).val : ℝ)) : ℝ) : ℝ) : ℂ)) := by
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
        = (2 * Real.pi / (L : ℝ)) *
            ((a.val : ℝ) * (n : ℝ) - (a.val : ℝ) * ((n : ZMod L).val : ℝ)) := by ring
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

private lemma lem33_fourierMatrix_conjTranspose_mul (d L : ℕ) [NeZero L] :
    (lem33_fourierMatrix d L)ᴴ * lem33_fourierMatrix d L = 1 := by
  have hLd_pos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos L) d)
  have hsqrt_sq : ((((L ^ d : ℕ) : ℝ).sqrt : ℂ)⁻¹) * ((((L ^ d : ℕ) : ℝ).sqrt : ℂ)⁻¹) =
      (((L ^ d : ℕ) : ℂ))⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hLd_pos),
      Complex.ofReal_natCast]
  ext k₁ k₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, lem33_fourierMatrix, star_mul',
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
            have := lem33_fourier_exp_mod (L := L) (x j) (((k₂ j).val : ℤ) - ((k₁ j).val : ℤ))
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
  simp_rw [lem33_zmod_fourier_sum]
  by_cases hEq : k₁ = k₂
  · subst hEq
    simp only [sub_self, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Matrix.one_apply_eq, Nat.cast_pow]
    have hLne : ((L : ℂ) ^ d) ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne L))
    exact inv_mul_cancel₀ hLne
  · simp only [Matrix.one_apply_ne hEq]
    have hne : ∃ j : Fin d, k₂ j - k₁ j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hEq
      ext j
      exact (sub_eq_zero.mp (hall j)).symm
    rcases hne with ⟨j₀, hj₀⟩
    have hprod0 : (∏ j : Fin d, if k₂ j - k₁ j = 0 then (L : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    rw [hprod0, mul_zero]

private lemma lem33_fourierMatrix_transpose (d L : ℕ) [NeZero L] :
    (lem33_fourierMatrix d L)ᵀ = lem33_fourierMatrix d L := by
  ext x k
  simp only [Matrix.transpose_apply, lem33_fourierMatrix, torusMom]
  refine congr_arg (((((L ^ d : ℕ) : ℝ).sqrt : ℂ)⁻¹) * ·)
    (congr_arg Complex.exp (congr_arg (Complex.I * ·) ?_))
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congr_arg Complex.ofReal (by ring)

private lemma lem33_fourierMatrix_mul_conjTranspose (d L : ℕ) [NeZero L] :
    lem33_fourierMatrix d L * (lem33_fourierMatrix d L)ᴴ = 1 := by
  have h := congr_arg Matrix.transpose (lem33_fourierMatrix_conjTranspose_mul d L)
  rw [Matrix.transpose_mul, Matrix.transpose_one, lem33_fourierMatrix_transpose] at h
  have hconj : ((lem33_fourierMatrix d L)ᴴ)ᵀ = (lem33_fourierMatrix d L)ᴴ := by
    ext x k
    simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply]
    have := congr_fun (congr_fun (lem33_fourierMatrix_transpose d L) k) x
    simpa [Matrix.transpose_apply] using congr_arg star this
  rwa [hconj] at h

private lemma lem33_hoppingMatrix_mul_fourierMatrix {d L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    hoppingMatrix d L * lem33_fourierMatrix d L =
      lem33_fourierMatrix d L * Matrix.diagonal (fun k => (dispersion d (torusMom L k) : ℂ)) := by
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
      (fun j : Fin d =>
        ({Function.update x j (x j + 1), Function.update x j (x j - 1)} : Finset (Torus d L))) := by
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
    have : (1 : ZMod L) = -1 :=
      add_left_cancel (by simpa [sub_eq_add_neg] using hj : x j + 1 = x j + (-1))
    exact h1ne this
  have hlhs : (∑ y : Torus d L, (if torusAdj x y then (-1 : ℂ) else 0) * lem33_fourierMatrix d L y k) =
      -∑ j : Fin d, (lem33_fourierMatrix d L (Function.update x j (x j + 1)) k +
          lem33_fourierMatrix d L (Function.update x j (x j - 1)) k) := by
    calc _ = ∑ y ∈ Finset.univ.filter (fun y => torusAdj x y), -lem33_fourierMatrix d L y k := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> simp
      _ = -(∑ y ∈ Finset.univ.biUnion (fun j : Fin d =>
            ({Function.update x j (x j + 1), Function.update x j (x j - 1)} : Finset (Torus d L))),
            lem33_fourierMatrix d L y k) := by
          rw [hnbr_set, Finset.sum_neg_distrib]
      _ = -∑ j : Fin d, (lem33_fourierMatrix d L (Function.update x j (x j + 1)) k +
            lem33_fourierMatrix d L (Function.update x j (x j - 1)) k) := by
          rw [Finset.sum_biUnion hdisj]
          congr 1
          refine Finset.sum_congr rfl fun j _ => Finset.sum_pair (hpair_ne j)
  rw [hlhs]
  have hstep : ∀ j : Fin d,
      lem33_fourierMatrix d L (Function.update x j (x j + 1)) k +
        lem33_fourierMatrix d L (Function.update x j (x j - 1)) k =
      lem33_fourierMatrix d L x k * (2 * (Real.cos (torusMom L k j) : ℂ)) := by
    intro j
    have hshift : ∀ s : ℤ,
        lem33_fourierMatrix d L (Function.update x j (x j + (s : ZMod L))) k =
        lem33_fourierMatrix d L x k * Complex.exp (Complex.I * ((torusMom L k j * (s : ℝ) : ℝ) : ℂ)) := by
      intro s
      simp only [lem33_fourierMatrix]
      rw [mul_assoc, ← Complex.exp_add]
      congr 1
      have hupd : ∑ i : Fin d, ((torusMom L k i *
              (((Function.update x j (x j + (s : ZMod L)) i).val : ℝ)) : ℝ) : ℂ) =
          (∑ i : Fin d, ((torusMom L k i * ((x i).val : ℝ) : ℝ) : ℂ)) -
            ((torusMom L k j * ((x j).val : ℝ) : ℝ) : ℂ) +
            ((torusMom L k j * (((x j + (s : ZMod L)).val : ℝ)) : ℝ) : ℂ) := by
        have h1 := Finset.add_sum_erase Finset.univ
          (fun i => ((torusMom L k i *
            (((Function.update x j (x j + (s : ZMod L)) i).val : ℝ)) : ℝ) : ℂ))
          (Finset.mem_univ j)
        have h2 := Finset.add_sum_erase Finset.univ
          (fun i => ((torusMom L k i * ((x i).val : ℝ) : ℝ) : ℂ))
          (Finset.mem_univ j)
        have heq : ∑ i ∈ Finset.univ.erase j,
            ((torusMom L k i *
              (((Function.update x j (x j + (s : ZMod L)) i).val : ℝ)) : ℝ) : ℂ) =
            ∑ i ∈ Finset.univ.erase j, ((torusMom L k i * ((x i).val : ℝ) : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [← h1, Function.update_self, heq]
        linear_combination h2
      rw [hupd]
      have hexp : Complex.exp (Complex.I * ((torusMom L k j * (((x j + (s : ZMod L)).val : ℝ)) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((torusMom L k j * (((x j).val : ℝ) + (s : ℝ)) : ℝ) : ℂ)) := by
        have hmod := lem33_fourier_exp_mod (L := L) (k j) (((x j).val : ℤ) + s)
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

private lemma lem33_fourier_proj_diag {d L : ℕ} [NeZero L] (Ω : Finset (Torus d L))
    (k : Torus d L) :
    (((lem33_fourierMatrix d L)ᴴ * projMatrix Ω * lem33_fourierMatrix d L) k k).re =
      (Ω.card : ℝ) / ((L ^ d : ℕ) : ℝ) := by
  have hLd_pos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos L) d)
  have hsqrt_sq : ((((L ^ d : ℕ) : ℝ).sqrt : ℂ)⁻¹) * ((((L ^ d : ℕ) : ℝ).sqrt : ℂ)⁻¹) =
      (((L ^ d : ℕ) : ℂ))⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hLd_pos),
      Complex.ofReal_natCast]
  have hentry :
      ((lem33_fourierMatrix d L)ᴴ * projMatrix Ω * lem33_fourierMatrix d L) k k =
      ((Ω.card : ℂ) / ((L ^ d : ℕ) : ℂ)) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, projMatrix, Matrix.diagonal_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hterm : ∀ x : Torus d L,
        (if x ∈ Ω then star (lem33_fourierMatrix d L x k) else 0) * lem33_fourierMatrix d L x k =
        if x ∈ Ω then (((L ^ d : ℕ) : ℂ))⁻¹ else 0 := by
      intro x
      by_cases hx : x ∈ Ω
      · simp only [hx, ↓reduceIte, lem33_fourierMatrix, star_mul', Complex.star_def, map_inv₀,
          Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, map_sum, neg_mul]
        calc ((((L ^ d : ℕ) : ℝ).sqrt : ℂ)⁻¹ *
              Complex.exp (-(Complex.I * ∑ j : Fin d, ((torusMom L k j * ((x j).val : ℝ) : ℝ) : ℂ)))) *
              ((((L ^ d : ℕ) : ℝ).sqrt : ℂ)⁻¹ *
              Complex.exp (Complex.I * ∑ j : Fin d, ((torusMom L k j * ((x j).val : ℝ) : ℝ) : ℂ)))
            = (((((L ^ d : ℕ) : ℝ).sqrt : ℂ)⁻¹) * ((((L ^ d : ℕ) : ℝ).sqrt : ℂ)⁻¹)) *
              (Complex.exp (-(Complex.I * ∑ j : Fin d, ((torusMom L k j * ((x j).val : ℝ) : ℝ) : ℂ))) *
               Complex.exp (Complex.I * ∑ j : Fin d, ((torusMom L k j * ((x j).val : ℝ) : ℝ) : ℂ))) := by
              ring
          _ = (((L ^ d : ℕ) : ℂ))⁻¹ * Complex.exp 0 := by
              rw [hsqrt_sq, ← Complex.exp_add, neg_add_cancel]
          _ = (((L ^ d : ℕ) : ℂ))⁻¹ := by rw [Complex.exp_zero, mul_one]
      · simp [hx]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, div_eq_mul_inv]
  rw [hentry, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    Complex.ofReal_re]

private lemma lem33_freePressureL_le_finitePressure {d L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (U : Repulsion) (T : ℝ) (hT : 0 < T) (μ μh : ℝ) :
    freePressureL d L T μ ≤ finitePressure d L U T μ μh := by
  have hLd_pos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos L) d)
  have hcard : (Fintype.card (Torus d L) : ℝ) = ((L ^ d : ℕ) : ℝ) := by
    simp [Fintype.card_pi, ZMod.card]
  have hgas := freeGasDM_diag_identity (d := d) hL T hT μ
  let f : State d L U :=
    { heavyLaw := fun W => if W = ∅ then 1 else 0
      heavyLaw_nonneg := fun W => by split_ifs <;> norm_num
      heavyLaw_sum := by simp
      dm := fun W => if W = ∅ then freeGasDM d L T μ else 0
      dm_admissible := fun W => by
        by_cases hW : W = ∅
        · subst hW
          simp only [↓reduceIte]
          exact ⟨hgas.1, fun _ x hx => (Finset.notMem_empty x hx).elim⟩
        · simp only [hW, ↓reduceIte]
          exact lem33_admissibleDM_zero U W }
  have hsh : shannonEnt f.heavyLaw = 0 := by
    unfold shannonEnt
    suffices h : ∑ W : Finset (Torus d L), f.heavyLaw W * Real.log (f.heavyLaw W) = 0 by
      rw [h, neg_zero]
    refine Finset.sum_eq_zero fun W _ => ?_
    dsimp only [f]
    split_ifs <;> simp
  have hF : freeEnergyFunc d L U T μ μh f = -freePressureL d L T μ * ((L ^ d : ℕ) : ℝ) := by
    unfold freeEnergyFunc
    rw [hsh, mul_zero, sub_zero]
    have hsum : (∑ W : Finset (Torus d L), f.heavyLaw W *
        (elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) - μh * (W.card : ℝ))) =
        elecEnergy U μ ∅ (freeGasDM d L T μ) - T * trBinEnt (freeGasDM d L T μ) := by
      have hterm : ∀ W : Finset (Torus d L),
          f.heavyLaw W * (elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) - μh * (W.card : ℝ)) =
          if W = ∅ then elecEnergy U μ ∅ (freeGasDM d L T μ) - T * trBinEnt (freeGasDM d L T μ)
          else 0 := by
        intro W
        by_cases hW : W = ∅
        · subst hW; simp [f]
        · simp [f, hW]
      simp_rw [hterm]
      simp
    rw [hsum]
    have hu0 : elecEnergy U μ ∅ (freeGasDM d L T μ) =
        ((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) *
          freeGasDM d L T μ).trace.re := by
      unfold elecEnergy
      cases U <;> simp
    rw [hu0]
    unfold trBinEnt
    have htr_sub :
        ((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) *
          freeGasDM d L T μ).trace.re - T * (opBinEnt (freeGasDM d L T μ)).trace.re =
        ∑ x : Torus d L,
          (((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) *
            freeGasDM d L T μ - (T : ℂ) • opBinEnt (freeGasDM d L T μ)) x x).re := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.re_sum, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [htr_sub]
    simp_rw [hgas.2]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_comm]
  have hvar := freeEnergyFunc_ge_neg_finitePressure hL U T hT μ μh f
  rw [hF] at hvar
  have hle : freePressureL d L T μ * ((L ^ d : ℕ) : ℝ) ≤
      finitePressure d L U T μ μh * ((L ^ d : ℕ) : ℝ) := by linarith
  exact le_of_mul_le_mul_right hle hLd_pos

private lemma lem33_muh_le_finitePressure {d L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (U : Repulsion) (T : ℝ) (hT : 0 < T) (μ μh : ℝ) :
    μh ≤ finitePressure d L U T μ μh := by
  have hLd_pos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos L) d)
  have hcard : (Fintype.card (Torus d L) : ℝ) = ((L ^ d : ℕ) : ℝ) := by
    simp [Fintype.card_pi, ZMod.card]
  let f : State d L U :=
    { heavyLaw := fun W => if W = Finset.univ then 1 else 0
      heavyLaw_nonneg := fun W => by split_ifs <;> norm_num
      heavyLaw_sum := by simp
      dm := fun _ => 0
      dm_admissible := fun W => lem33_admissibleDM_zero U W }
  have hsh : shannonEnt f.heavyLaw = 0 := by
    unfold shannonEnt
    suffices h : ∑ W : Finset (Torus d L), f.heavyLaw W * Real.log (f.heavyLaw W) = 0 by
      rw [h, neg_zero]
    refine Finset.sum_eq_zero fun W _ => ?_
    dsimp only [f]
    split_ifs <;> simp
  have he0 : elecEnergy U μ Finset.univ (0 : Matrix (Torus d L) (Torus d L) ℂ) = 0 := by
    unfold elecEnergy
    cases U <;> simp
  have hF : freeEnergyFunc d L U T μ μh f = -μh * ((L ^ d : ℕ) : ℝ) := by
    unfold freeEnergyFunc
    rw [hsh, mul_zero, sub_zero]
    have hterm : ∀ W : Finset (Torus d L),
        f.heavyLaw W * (elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) - μh * (W.card : ℝ)) =
        if W = Finset.univ then -μh * ((L ^ d : ℕ) : ℝ) else 0 := by
      intro W
      by_cases hW : W = Finset.univ
      · subst hW
        simp only [f, ↓reduceIte, one_mul, he0, lem33_trBinEnt_zero, mul_zero, sub_zero,
          Finset.card_univ, hcard]
        ring
      · simp [f, hW]
    simp_rw [hterm]
    simp
  have hvar := freeEnergyFunc_ge_neg_finitePressure hL U T hT μ μh f
  rw [hF] at hvar
  have hle : μh * ((L ^ d : ℕ) : ℝ) ≤ finitePressure d L U T μ μh * ((L ^ d : ℕ) : ℝ) := by
    linarith
  exact le_of_mul_le_mul_right hle hLd_pos

private lemma lem33_freePressureZeroL_le_freePressureL {d L : ℕ} [NeZero L]
    (T : ℝ) (hT : 0 < T) (μ : ℝ) :
    (∑ k : Torus d L, max 0 (μ - dispersion d (torusMom L k))) / ((L ^ d : ℕ) : ℝ) ≤
      freePressureL d L T μ := by
  have hLd_pos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos L) d)
  unfold freePressureL
  rw [div_mul_eq_mul_div, Finset.mul_sum]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hLd_pos)
  refine Finset.sum_le_sum fun k _ => ?_
  set a : ℝ := dispersion d (torusMom L k) - μ
  have hneg : μ - dispersion d (torusMom L k) = -a := by dsimp [a]; ring
  rw [hneg]
  by_cases ha : 0 ≤ a
  · rw [max_eq_left (by linarith)]
    exact mul_nonneg (le_of_lt hT) (Real.log_nonneg (by linarith [Real.exp_pos (-a / T)]))
  · push Not at ha
    rw [max_eq_right (by linarith)]
    have hprod : 1 + Real.exp (-a / T) = Real.exp (-a / T) * (1 + Real.exp (a / T)) := by
      rw [mul_add, mul_one, ← Real.exp_add]
      have : -a / T + a / T = 0 := by ring
      rw [this, Real.exp_zero, add_comm]
    have hlog : T * Real.log (1 + Real.exp (-a / T)) = -a + T * Real.log (1 + Real.exp (a / T)) := by
      rw [hprod, Real.log_mul (ne_of_gt (Real.exp_pos _)) (by linarith [Real.exp_pos (a / T)]),
        Real.log_exp, mul_add]
      have : T * (-a / T) = -a := by field_simp [ne_of_gt hT]
      rw [this]
    rw [hlog]
    have hge1 : (1 : ℝ) ≤ 1 + Real.exp (a / T) := by linarith [Real.exp_pos (a / T)]
    linarith [mul_nonneg (le_of_lt hT) (Real.log_nonneg hge1)]

private lemma lem33_minimizer_isSubgrad2 {d L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (U : Repulsion) (T : ℝ) (hT : 0 < T) (μ μh : ℝ) (f : State d L U)
    (hf : freeEnergyFunc d L U T μ μh f = -finitePressure d L U T μ μh * ((L ^ d : ℕ) : ℝ)) :
    IsSubgrad2 (fun p : ℝ × ℝ => finitePressure d L U T p.1 p.2)
      (μ, μh) (elecDensityFinite f, heavyDensityFinite f) := by
  have hLd_pos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos L) d)
  intro q
  have hdiff : freeEnergyFunc d L U T q.1 q.2 f - freeEnergyFunc d L U T μ μh f =
      -(q.1 - μ) * (elecDensityFinite f * ((L ^ d : ℕ) : ℝ)) -
      (q.2 - μh) * (heavyDensityFinite f * ((L ^ d : ℕ) : ℝ)) := by
    have hWdiff : ∀ W : Finset (Torus d L),
        (elecEnergy U q.1 W (f.dm W) - T * trBinEnt (f.dm W) - q.2 * (W.card : ℝ)) -
        (elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) - μh * (W.card : ℝ)) =
        -(q.1 - μ) * (f.dm W).trace.re - (q.2 - μh) * (W.card : ℝ) := by
      intro W
      have helec : elecEnergy U q.1 W (f.dm W) - elecEnergy U μ W (f.dm W) =
          -(q.1 - μ) * (f.dm W).trace.re := by
        unfold elecEnergy
        have hexp : ∀ r : ℝ,
            ((hoppingMatrix d L - (r : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) *
              f.dm W).trace.re =
            (hoppingMatrix d L * f.dm W).trace.re - r * (f.dm W).trace.re := by
          intro r
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
            Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
        rw [hexp q.1, hexp μ]
        cases U <;> ring
      linarith
    unfold freeEnergyFunc
    have hsub :
        (∑ W : Finset (Torus d L), f.heavyLaw W *
          (elecEnergy U q.1 W (f.dm W) - T * trBinEnt (f.dm W) - q.2 * (W.card : ℝ))) -
        (∑ W : Finset (Torus d L), f.heavyLaw W *
          (elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) - μh * (W.card : ℝ))) =
        ∑ W : Finset (Torus d L), f.heavyLaw W *
          (-(q.1 - μ) * (f.dm W).trace.re - (q.2 - μh) * (W.card : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun W _ => ?_
      rw [← mul_sub, hWdiff W]
    have he_eq : elecDensityFinite f * ((L ^ d : ℕ) : ℝ) =
        ∑ W : Finset (Torus d L), f.heavyLaw W * (f.dm W).trace.re :=
      div_mul_cancel₀ _ (ne_of_gt hLd_pos)
    have hh_eq : heavyDensityFinite f * ((L ^ d : ℕ) : ℝ) =
        ∑ W : Finset (Torus d L), f.heavyLaw W * (W.card : ℝ) :=
      div_mul_cancel₀ _ (ne_of_gt hLd_pos)
    have hrhs :
        ∑ W : Finset (Torus d L), f.heavyLaw W *
          (-(q.1 - μ) * (f.dm W).trace.re - (q.2 - μh) * (W.card : ℝ)) =
        -(q.1 - μ) * (∑ W : Finset (Torus d L), f.heavyLaw W * (f.dm W).trace.re) -
        (q.2 - μh) * (∑ W : Finset (Torus d L), f.heavyLaw W * (W.card : ℝ)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun W _ => by ring
    rw [he_eq, hh_eq]
    linarith [hsub, hrhs]
  have hvar := freeEnergyFunc_ge_neg_finitePressure hL U T hT q.1 q.2 f
  have hmul : (finitePressure d L U T μ μh + elecDensityFinite f * (q.1 - μ) +
      heavyDensityFinite f * (q.2 - μh)) * ((L ^ d : ℕ) : ℝ) ≤
      finitePressure d L U T q.1 q.2 * ((L ^ d : ℕ) : ℝ) := by
    linarith [hdiff, hf, hvar]
  exact le_of_mul_le_mul_right hmul hLd_pos

private lemma lem33_pressure_convexOn {d : ℕ} {U : Repulsion} {T : ℝ} {hT : 0 < T}
    (sys : InfiniteSystemInput d U T hT) :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ => pressure d U T p.1 p.2) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab => ?_⟩
  have hlim_lhs := sys.pressure_tendsto (a * p₁.1 + b * p₂.1) (a * p₁.2 + b * p₂.2)
  have hlim_rhs : Filter.Tendsto
      (fun L : ℕ => a * finitePressureNat d L U T p₁.1 p₁.2 +
        b * finitePressureNat d L U T p₂.1 p₂.2)
      Filter.atTop (nhds (a * pressure d U T p₁.1 p₁.2 + b * pressure d U T p₂.1 p₂.2)) :=
    ((sys.pressure_tendsto p₁.1 p₁.2).const_mul a).add
      ((sys.pressure_tendsto p₂.1 p₂.2).const_mul b)
  have hev : ∀ᶠ L : ℕ in Filter.atTop,
      finitePressureNat d L U T (a * p₁.1 + b * p₂.1) (a * p₁.2 + b * p₂.2) ≤
      a * finitePressureNat d L U T p₁.1 p₁.2 + b * finitePressureNat d L U T p₂.1 p₂.2 := by
    filter_upwards [Filter.eventually_ge_atTop 3] with L hL
    have : NeZero L := neZeroOfThreeLe hL
    have hconv := (finitePressure_convex (d := d) hL U T hT).2
      (Set.mem_univ p₁) (Set.mem_univ p₂) ha hb hab
    simpa [finitePressureNat, hL, Prod.smul_mk, smul_eq_mul] using hconv
  simpa [Prod.smul_mk, smul_eq_mul] using le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev

private lemma lem33_tendsto_of_subgrad_and_hasFDerivAt {d : ℕ} {U : Repulsion} {T : ℝ} {hT : 0 < T}
    (sys : InfiniteSystemInput d U T hT) (μ' μh' r_e r_h : ℝ)
    (hderiv : HasFDerivAt (fun p : ℝ × ℝ => pressure d U T p.1 p.2)
      (r_e • ContinuousLinearMap.fst ℝ ℝ ℝ + r_h • ContinuousLinearMap.snd ℝ ℝ ℝ) (μ', μh'))
    (ρseq gseq : ℕ → ℝ)
    (hsub : ∀ (L : ℕ) (hL : 3 ≤ L),
      letI : NeZero L := neZeroOfThreeLe hL
      IsSubgrad2 (fun p : ℝ × ℝ => finitePressure d L U T p.1 p.2) (μ', μh') (ρseq L, gseq L)) :
    Filter.Tendsto ρseq Filter.atTop (nhds r_e) ∧
    Filter.Tendsto gseq Filter.atTop (nhds r_h) := by
  have h1d : ∀ (dir : ℝ × ℝ) (r : ℝ) (xseq : ℕ → ℝ),
      (∀ (L : ℕ) (hL : 3 ≤ L) (t : ℝ),
        finitePressureNat d L U T μ' μh' + xseq L * t ≤
          finitePressureNat d L U T (μ' + t * dir.1) (μh' + t * dir.2)) →
      Filter.Tendsto
        (slope (fun t : ℝ => pressure d U T (μ' + t * dir.1) (μh' + t * dir.2)) 0)
        (nhdsWithin 0 {0}ᶜ) (nhds r) →
      Filter.Tendsto xseq Filter.atTop (nhds r) := by
    intro dir r xseq hline hslope
    rw [Metric.tendsto_atTop]
    intro η hη
    rw [Metric.tendsto_nhdsWithin_nhds] at hslope
    obtain ⟨δ, hδ, hδ_prop⟩ := hslope (η / 2) (half_pos hη)
    set t : ℝ := δ / 2
    have ht_pos : 0 < t := half_pos hδ
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have hpos_dist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; dsimp only [t]; linarith
    have hneg_dist : dist (-t) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht_pos]; dsimp only [t]; linarith
    have hpos_slope := hδ_prop (show t ∈ ({0}ᶜ : Set ℝ) from ht_ne) hpos_dist
    have hneg_slope := hδ_prop (show -t ∈ ({0}ᶜ : Set ℝ) from neg_ne_zero.mpr ht_ne) hneg_dist
    simp only [slope_def_field, sub_zero, zero_mul, add_zero, Real.dist_eq] at hpos_slope hneg_slope
    have hhi_lim : (pressure d U T (μ' + t * dir.1) (μh' + t * dir.2) - pressure d U T μ' μh') / t <
        r + η / 2 := by
      linarith [(abs_lt.mp hpos_slope).2]
    have hlo_lim : r - η / 2 <
        (pressure d U T μ' μh' - pressure d U T (μ' + (-t) * dir.1) (μh' + (-t) * dir.2)) / t := by
      have heq : (pressure d U T (μ' + (-t) * dir.1) (μh' + (-t) * dir.2) - pressure d U T μ' μh') / (-t) =
          (pressure d U T μ' μh' - pressure d U T (μ' + (-t) * dir.1) (μh' + (-t) * dir.2)) / t := by
        field_simp [ht_ne]; ring
      rw [heq] at hneg_slope
      linarith [(abs_lt.mp hneg_slope).1]
    have htend_hi : Filter.Tendsto
        (fun L : ℕ => (finitePressureNat d L U T (μ' + t * dir.1) (μh' + t * dir.2) -
          finitePressureNat d L U T μ' μh') / t)
        Filter.atTop
        (nhds ((pressure d U T (μ' + t * dir.1) (μh' + t * dir.2) - pressure d U T μ' μh') / t)) :=
      ((sys.pressure_tendsto _ _).sub (sys.pressure_tendsto _ _)).div_const t
    have htend_lo : Filter.Tendsto
        (fun L : ℕ => (finitePressureNat d L U T μ' μh' -
          finitePressureNat d L U T (μ' + (-t) * dir.1) (μh' + (-t) * dir.2)) / t)
        Filter.atTop
        (nhds ((pressure d U T μ' μh' -
          pressure d U T (μ' + (-t) * dir.1) (μh' + (-t) * dir.2)) / t)) :=
      ((sys.pressure_tendsto _ _).sub (sys.pressure_tendsto _ _)).div_const t
    have hev_hi : ∀ᶠ L : ℕ in Filter.atTop,
        (finitePressureNat d L U T (μ' + t * dir.1) (μh' + t * dir.2) -
          finitePressureNat d L U T μ' μh') / t < r + η :=
      htend_hi.eventually (gt_mem_nhds (by linarith))
    have hev_lo : ∀ᶠ L : ℕ in Filter.atTop,
        r - η < (finitePressureNat d L U T μ' μh' -
          finitePressureNat d L U T (μ' + (-t) * dir.1) (μh' + (-t) * dir.2)) / t :=
      htend_lo.eventually (lt_mem_nhds (by linarith))
    have hev_all := (Filter.eventually_ge_atTop 3).and (hev_hi.and hev_lo)
    rw [Filter.eventually_atTop] at hev_all
    rcases hev_all with ⟨N, hN⟩
    refine ⟨N, fun L hL => ?_⟩
    rcases hN L hL with ⟨hL3, hhi, hlo⟩
    have h1 := hline L hL3 t
    have h2 := hline L hL3 (-t)
    have hx_le : xseq L ≤ (finitePressureNat d L U T (μ' + t * dir.1) (μh' + t * dir.2) -
        finitePressureNat d L U T μ' μh') / t := by
      rw [le_div_iff₀ ht_pos]; linarith
    have hx_ge : (finitePressureNat d L U T μ' μh' -
        finitePressureNat d L U T (μ' + (-t) * dir.1) (μh' + (-t) * dir.2)) / t ≤ xseq L := by
      rw [div_le_iff₀ ht_pos]; linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  constructor
  · refine h1d (1, 0) r_e ρseq (fun L hL t => ?_) ?_
    · have : NeZero L := neZeroOfThreeLe hL
      have h := hsub L hL (μ' + t, μh')
      simp only [finitePressureNat, hL, ↓reduceDIte, mul_one, mul_zero, add_zero] at h ⊢
      linarith
    · have hinner : HasDerivAt (fun t : ℝ => (μ' + t * 1, μh' + t * 0)) (1, 0) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => μ' + t * 1) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add μ'
        have h2 : HasDerivAt (fun _ : ℝ => μh') 0 0 := hasDerivAt_const 0 μh'
        simpa [mul_zero, add_zero] using h1.prodMk h2
      have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hderiv) hinner
      have hslope := hasDerivAt_iff_tendsto_slope.mp hcomp
      simpa [Function.comp_def] using hslope
  · refine h1d (0, 1) r_h gseq (fun L hL t => ?_) ?_
    · have : NeZero L := neZeroOfThreeLe hL
      have h := hsub L hL (μ', μh' + t)
      simp only [finitePressureNat, hL, ↓reduceDIte, mul_one, mul_zero, add_zero] at h ⊢
      linarith
    · have hinner : HasDerivAt (fun t : ℝ => (μ' + t * 0, μh' + t * 1)) (0, 1) 0 := by
        have h1 : HasDerivAt (fun _ : ℝ => μ') 0 0 := hasDerivAt_const 0 μ'
        have h2 : HasDerivAt (fun t : ℝ => μh' + t * 1) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add μh'
        simpa [mul_zero, add_zero] using h1.prodMk h2
      have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hderiv) hinner
      have hslope := hasDerivAt_iff_tendsto_slope.mp hcomp
      simpa [Function.comp_def] using hslope

private lemma lem33_elecEnergy_decouple {d L : ℕ} [NeZero L] (hd : 2 ≤ d)
    (μ : ℝ) (hμ_abs : |μ| ≤ 2 * (d : ℝ)) (U : Repulsion) (hU : U.ge (16 * (d : ℝ)))
    (W : Finset (Torus d L)) (Γ : Matrix (Torus d L) (Torus d L) ℂ)
    (hΓ : AdmissibleDM U W Γ) :
    let Ω : Finset (Torus d L) := Finset.univ \ W
    let G_W : Matrix (Torus d L) (Torus d L) ℂ := projMatrix Ω * Γ * projMatrix Ω
    ((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) * G_W).trace.re -
      (1 / 2 : ℝ) * (bdryCard W : ℝ) ≤ elecEnergy U μ W Γ := by
  intro Ω G_W
  have hΓ_psd : Γ.PosSemidef := hΓ.1.1
  have hΓ_symm : ∀ x y : Torus d L, (Γ x y).re = (Γ y x).re := by
    intro x y
    have := congr_arg Complex.re (congr_fun (congr_fun hΓ_psd.isHermitian y) x)
    simpa [Matrix.conjTranspose_apply] using this
  have hΓ_diag : ∀ x : Torus d L, 0 ≤ (Γ x x).re ∧ (Γ x x).re ≤ 1 :=
    lem33_isOneParticleDM_diag_bounds hΓ.1
  have hGW_tr :
      ((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) * G_W).trace.re =
      (∑ x : Torus d L, ∑ y : Torus d L,
        if x ∉ W ∧ y ∉ W ∧ torusAdj x y then -(Γ y x).re else 0) -
      μ * ∑ x : Torus d L, if x ∉ W then (Γ x x).re else 0 := by
    have hGW_entry : ∀ x y : Torus d L,
        G_W x y = if x ∉ W ∧ y ∉ W then Γ x y else 0 := by
      intro x y
      simp only [G_W, projMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, Ω, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      by_cases hx : x ∉ W <;> by_cases hy : y ∉ W <;> simp [hx, hy]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    congr 1
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, hoppingMatrix,
        hGW_entry]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hx : x ∉ W <;> by_cases hy : y ∉ W <;> by_cases ha : torusAdj x y <;>
        simp [hx, hy, ha]
    · congr 1
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, hGW_entry]
      refine Finset.sum_congr rfl fun x _ => by by_cases hx : x ∉ W <;> simp [hx]
  have helec_expand :
      ((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) * Γ).trace.re =
      (∑ x : Torus d L, ∑ y : Torus d L, if torusAdj x y then -(Γ y x).re else 0) -
        μ * ∑ x : Torus d L, (Γ x x).re := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    congr 1
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, hoppingMatrix]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    · congr 1
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  rw [hGW_tr]
  cases U with
  | infinite =>
    have hzero_row : ∀ x ∈ W, ∀ y : Torus d L, Γ x y = 0 := hΓ.2 rfl
    have hzero_col : ∀ x : Torus d L, ∀ y ∈ W, Γ x y = 0 := by
      intro x y hy
      have h := congr_fun (congr_fun hΓ_psd.isHermitian x) y
      simp only [Matrix.conjTranspose_apply] at h
      rw [← h, hzero_row y hy x, star_zero]
    unfold elecEnergy
    rw [helec_expand, add_zero]
    have heq :
        (∑ x : Torus d L, ∑ y : Torus d L,
          if x ∉ W ∧ y ∉ W ∧ torusAdj x y then -(Γ y x).re else 0) -
        μ * (∑ x : Torus d L, if x ∉ W then (Γ x x).re else 0) =
        (∑ x : Torus d L, ∑ y : Torus d L, if torusAdj x y then -(Γ y x).re else 0) -
        μ * ∑ x : Torus d L, (Γ x x).re := by
      congr 1
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        by_cases hx : x ∉ W <;> by_cases hy : y ∉ W <;> by_cases ha : torusAdj x y
        · simp [hx, hy, ha]
        · simp [hx, hy, ha]
        · push Not at hy; simp [hx, hy, ha, hzero_row y hy x]
        · push Not at hy; simp [hx, hy, ha]
        · push Not at hx; simp [hx, hy, ha, hzero_col y x hx]
        · push Not at hx; simp [hx, hy, ha]
        · push Not at hx; simp [hx, hy, ha, hzero_col y x hx]
        · push Not at hx; simp [hx, hy, ha]
      · congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∉ W
        · simp [hx]
        · push Not at hx; simp [hx, hzero_row x hx x]
    rw [heq]
    have hbc : (0 : ℝ) ≤ (bdryCard W : ℝ) := Nat.cast_nonneg _
    linarith
  | finite u =>
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hu : 16 * (d : ℝ) ≤ u := hU
    have hu_pos : (0 : ℝ) < u := by linarith
    unfold elecEnergy
    rw [helec_expand]
    have hhop_split :
        (∑ x : Torus d L, ∑ y : Torus d L, if torusAdj x y then -(Γ y x).re else 0) =
        (∑ x : Torus d L, ∑ y : Torus d L, if x ∉ W ∧ y ∉ W ∧ torusAdj x y then -(Γ y x).re else 0) +
        (∑ x : Torus d L, ∑ y : Torus d L, if x ∉ W ∧ y ∈ W ∧ torusAdj x y then -2 * (Γ x y).re else 0) +
        (∑ x : Torus d L, ∑ y : Torus d L, if x ∈ W ∧ y ∈ W ∧ torusAdj x y then -(Γ y x).re else 0) := by
      have hswap_OW :
          (∑ x : Torus d L, ∑ y : Torus d L, if x ∈ W ∧ y ∉ W ∧ torusAdj x y then -(Γ y x).re else 0) =
          (∑ x : Torus d L, ∑ y : Torus d L, if x ∉ W ∧ y ∈ W ∧ torusAdj x y then -(Γ x y).re else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        by_cases hx : x ∉ W <;> by_cases hy : y ∈ W <;> by_cases ha : torusAdj x y
        · simp [hx, hy, ha, lem33_torusAdj_symm ha]
        · have ha' : ¬ torusAdj y x := fun h => ha (lem33_torusAdj_symm h)
          simp [hx, hy, ha, ha']
        all_goals simp [hx, hy]
      have hpt : ∀ x y : Torus d L,
          (if torusAdj x y then -(Γ y x).re else 0) =
          (if x ∉ W ∧ y ∉ W ∧ torusAdj x y then -(Γ y x).re else 0) +
          (if x ∉ W ∧ y ∈ W ∧ torusAdj x y then -(Γ x y).re else 0) +
          (if x ∈ W ∧ y ∉ W ∧ torusAdj x y then -(Γ y x).re else 0) +
          (if x ∈ W ∧ y ∈ W ∧ torusAdj x y then -(Γ y x).re else 0) := by
        intro x y
        by_cases hx : x ∈ W <;> by_cases hy : y ∈ W <;> by_cases ha : torusAdj x y <;>
          simp [hx, hy, ha, hΓ_symm x y]
      calc (∑ x : Torus d L, ∑ y : Torus d L, if torusAdj x y then -(Γ y x).re else 0)
          = (∑ x : Torus d L, ∑ y : Torus d L, if x ∉ W ∧ y ∉ W ∧ torusAdj x y then -(Γ y x).re else 0) +
            (∑ x : Torus d L, ∑ y : Torus d L, if x ∉ W ∧ y ∈ W ∧ torusAdj x y then -(Γ x y).re else 0) +
            (∑ x : Torus d L, ∑ y : Torus d L, if x ∈ W ∧ y ∉ W ∧ torusAdj x y then -(Γ y x).re else 0) +
            (∑ x : Torus d L, ∑ y : Torus d L, if x ∈ W ∧ y ∈ W ∧ torusAdj x y then -(Γ y x).re else 0) := by
            simp_rw [hpt, Finset.sum_add_distrib]
        _ = _ := by
            rw [hswap_OW]
            have h2 :
                (∑ x : Torus d L, ∑ y : Torus d L, if x ∉ W ∧ y ∈ W ∧ torusAdj x y then -(Γ x y).re else 0) +
                (∑ x : Torus d L, ∑ y : Torus d L, if x ∉ W ∧ y ∈ W ∧ torusAdj x y then -(Γ x y).re else 0) =
                ∑ x : Torus d L, ∑ y : Torus d L, if x ∉ W ∧ y ∈ W ∧ torusAdj x y then -2 * (Γ x y).re else 0 := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
            linarith
    have hbdry_sum :
        (∑ x : Torus d L, ∑ y : Torus d L,
          if x ∉ W ∧ y ∈ W ∧ torusAdj x y then (1 : ℝ) else 0) = (bdryCard W : ℝ) := by
      unfold bdryCard
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.product_eq_sprod,
        Finset.sum_product]
      simp
    have hcross :
        -(8 * (d : ℝ) / u) * (bdryCard W : ℝ) - (u / 4) * ∑ y ∈ W, (Γ y y).re ≤
        ∑ x : Torus d L, ∑ y : Torus d L,
          if x ∉ W ∧ y ∈ W ∧ torusAdj x y then -2 * (Γ x y).re else 0 := by
      have hpt : ∀ x y : Torus d L,
          -(8 * (d : ℝ) / u) - (u / (8 * (d : ℝ))) * (Γ y y).re ≤ -2 * (Γ x y).re := by
        intro x y
        have hq := lem33_posSemidef_quad_re hΓ_psd x y (8 * (d : ℝ)) (-u)
        have h8du : 0 < 8 * (d : ℝ) * u := by positivity
        have hdiv : 0 ≤ (8 * (d : ℝ) / u) * (Γ x x).re - 2 * (Γ x y).re +
            (u / (8 * (d : ℝ))) * (Γ y y).re := by
          have h1 := div_nonneg hq (le_of_lt h8du)
          have hid : ((8 * (d : ℝ)) ^ 2 * (Γ x x).re + 2 * (8 * (d : ℝ)) * (-u) * (Γ x y).re +
              (-u) ^ 2 * (Γ y y).re) / (8 * (d : ℝ) * u) =
              (8 * (d : ℝ) / u) * (Γ x x).re - 2 * (Γ x y).re +
                (u / (8 * (d : ℝ))) * (Γ y y).re := by
            field_simp [ne_of_gt hd_pos, ne_of_gt hu_pos]; ring
          rwa [hid] at h1
        have hcoeff : 0 ≤ 8 * (d : ℝ) / u := by positivity
        have hmul := mul_le_mul_of_nonneg_left (hΓ_diag x).2 hcoeff
        linarith
      have hsum_le :
          ∑ x : Torus d L, ∑ y : Torus d L,
            (if x ∉ W ∧ y ∈ W ∧ torusAdj x y then
              -(8 * (d : ℝ) / u) - (u / (8 * (d : ℝ))) * (Γ y y).re else 0) ≤
          ∑ x : Torus d L, ∑ y : Torus d L,
            if x ∉ W ∧ y ∈ W ∧ torusAdj x y then -2 * (Γ x y).re else 0 := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        split_ifs
        · exact hpt x y
        · exact le_rfl
      have hsplit_lhs :
          ∑ x : Torus d L, ∑ y : Torus d L,
            (if x ∉ W ∧ y ∈ W ∧ torusAdj x y then
              -(8 * (d : ℝ) / u) - (u / (8 * (d : ℝ))) * (Γ y y).re else 0) =
          -(8 * (d : ℝ) / u) * (bdryCard W : ℝ) -
          (u / (8 * (d : ℝ))) *
            (∑ y ∈ W, (Γ y y).re *
              ((Finset.univ.filter fun x : Torus d L => x ∉ W ∧ torusAdj x y).card : ℝ)) := by
        rw [← hbdry_sum]
        have h1 : ∀ x y : Torus d L,
            (if x ∉ W ∧ y ∈ W ∧ torusAdj x y then
              -(8 * (d : ℝ) / u) - (u / (8 * (d : ℝ))) * (Γ y y).re else 0) =
            (-(8 * (d : ℝ) / u) * if x ∉ W ∧ y ∈ W ∧ torusAdj x y then (1 : ℝ) else 0) -
            ((u / (8 * (d : ℝ))) * if x ∉ W ∧ y ∈ W ∧ torusAdj x y then (Γ y y).re else 0) := by
          intro x y; split_ifs <;> ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
        congr 2
        rw [Finset.sum_comm]
        rw [← Finset.sum_subset (Finset.subset_univ W)]
        · refine Finset.sum_congr rfl fun y hy => ?_
          have h2 : ∑ x : Torus d L, (if x ∉ W ∧ y ∈ W ∧ torusAdj x y then (Γ y y).re else 0) =
              ∑ x ∈ Finset.univ.filter (fun x : Torus d L => x ∉ W ∧ torusAdj x y), (Γ y y).re := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ => by simp [hy]
          rw [h2, Finset.sum_const, nsmul_eq_mul, mul_comm]
        · intro y _ hy
          exact Finset.sum_eq_zero fun x _ => by simp [hy]
      have hdeg_W :
          ∑ y ∈ W, (Γ y y).re *
            ((Finset.univ.filter fun x : Torus d L => x ∉ W ∧ torusAdj x y).card : ℝ) ≤
          (2 * (d : ℝ)) * ∑ y ∈ W, (Γ y y).re := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        have hcard : (Finset.univ.filter fun x : Torus d L => x ∉ W ∧ torusAdj x y).card ≤ 2 * d :=
          le_trans (Finset.card_le_card fun x hx => by
            rw [Finset.mem_filter] at hx ⊢; exact ⟨Finset.mem_univ _, lem33_torusAdj_symm hx.2.2⟩)
            (lem33_torusAdj_card_le y)
        have hcardR : ((Finset.univ.filter fun x : Torus d L => x ∉ W ∧ torusAdj x y).card : ℝ) ≤
            2 * (d : ℝ) := by exact_mod_cast hcard
        nlinarith [(hΓ_diag y).1]
      have hcoeff2 : 0 ≤ u / (8 * (d : ℝ)) := by positivity
      have hmul_deg : (u / (8 * (d : ℝ))) *
          (∑ y ∈ W, (Γ y y).re *
            ((Finset.univ.filter fun x : Torus d L => x ∉ W ∧ torusAdj x y).card : ℝ)) ≤
          (u / 4) * ∑ y ∈ W, (Γ y y).re := by
        have : (u / (8 * (d : ℝ))) * (2 * (d : ℝ)) = u / 4 := by
          field_simp [ne_of_gt hd_pos]; ring
        calc _ ≤ (u / (8 * (d : ℝ))) * ((2 * (d : ℝ)) * ∑ y ∈ W, (Γ y y).re) :=
              mul_le_mul_of_nonneg_left hdeg_W hcoeff2
          _ = (u / 4) * ∑ y ∈ W, (Γ y y).re := by rw [← mul_assoc, this]
      rw [hsplit_lhs] at hsum_le
      linarith
    have hWW :
        -(2 * (d : ℝ)) * ∑ x ∈ W, (Γ x x).re ≤
        ∑ x : Torus d L, ∑ y : Torus d L,
          if x ∈ W ∧ y ∈ W ∧ torusAdj x y then -(Γ y x).re else 0 := by
      have hpt : ∀ x y : Torus d L,
          -(1 / 2 : ℝ) * ((Γ x x).re + (Γ y y).re) ≤ -(Γ y x).re := by
        intro x y
        have hq := lem33_posSemidef_quad_re hΓ_psd x y 1 (-1)
        rw [hΓ_symm x y] at hq
        linarith
      have hsum_le :
          ∑ x : Torus d L, ∑ y : Torus d L,
            (if x ∈ W ∧ y ∈ W ∧ torusAdj x y then -(1 / 2 : ℝ) * ((Γ x x).re + (Γ y y).re) else 0) ≤
          ∑ x : Torus d L, ∑ y : Torus d L,
            if x ∈ W ∧ y ∈ W ∧ torusAdj x y then -(Γ y x).re else 0 := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        split_ifs
        · exact hpt x y
        · exact le_rfl
      have hsym :
          ∑ x : Torus d L, ∑ y : Torus d L,
            (if x ∈ W ∧ y ∈ W ∧ torusAdj x y then (Γ y y).re else 0) =
          ∑ x : Torus d L, ∑ y : Torus d L,
            (if x ∈ W ∧ y ∈ W ∧ torusAdj x y then (Γ x x).re else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        by_cases hx : x ∈ W <;> by_cases hy : y ∈ W <;> by_cases ha : torusAdj x y
        · simp [hx, hy, ha, lem33_torusAdj_symm ha]
        · have ha' : ¬ torusAdj y x := fun h => ha (lem33_torusAdj_symm h)
          simp [hx, hy, ha, ha']
        all_goals simp [hx, hy]
      have hcomb :
          ∑ x : Torus d L, ∑ y : Torus d L,
            (if x ∈ W ∧ y ∈ W ∧ torusAdj x y then -(1 / 2 : ℝ) * ((Γ x x).re + (Γ y y).re) else 0) =
          -∑ x ∈ W, (Γ x x).re *
            ((Finset.univ.filter fun y : Torus d L => y ∈ W ∧ torusAdj x y).card : ℝ) := by
        have h1 : ∀ x y : Torus d L,
            (if x ∈ W ∧ y ∈ W ∧ torusAdj x y then -(1 / 2 : ℝ) * ((Γ x x).re + (Γ y y).re) else 0) =
            -(1 / 2 : ℝ) * (if x ∈ W ∧ y ∈ W ∧ torusAdj x y then (Γ x x).re else 0) +
            -(1 / 2 : ℝ) * (if x ∈ W ∧ y ∈ W ∧ torusAdj x y then (Γ y y).re else 0) := by
          intro x y; split_ifs <;> ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hsym]
        have h2 : ∑ x : Torus d L, ∑ y : Torus d L,
            (if x ∈ W ∧ y ∈ W ∧ torusAdj x y then (Γ x x).re else 0) =
            ∑ x ∈ W, (Γ x x).re *
              ((Finset.univ.filter fun y : Torus d L => y ∈ W ∧ torusAdj x y).card : ℝ) := by
          rw [← Finset.sum_subset (Finset.subset_univ W)]
          · refine Finset.sum_congr rfl fun x hx => ?_
            have h3 : ∑ y : Torus d L, (if x ∈ W ∧ y ∈ W ∧ torusAdj x y then (Γ x x).re else 0) =
                ∑ y ∈ Finset.univ.filter (fun y : Torus d L => y ∈ W ∧ torusAdj x y), (Γ x x).re := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun y _ => by simp [hx]
            rw [h3, Finset.sum_const, nsmul_eq_mul, mul_comm]
          · intro x _ hx
            exact Finset.sum_eq_zero fun y _ => by simp [hx]
        rw [h2]; ring
      have hdeg_WW :
          ∑ x ∈ W, (Γ x x).re *
            ((Finset.univ.filter fun y : Torus d L => y ∈ W ∧ torusAdj x y).card : ℝ) ≤
          (2 * (d : ℝ)) * ∑ x ∈ W, (Γ x x).re := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        have hcard : (Finset.univ.filter fun y : Torus d L => y ∈ W ∧ torusAdj x y).card ≤ 2 * d :=
          le_trans (Finset.card_le_card fun y hy => by
            rw [Finset.mem_filter] at hy ⊢; exact ⟨Finset.mem_univ _, hy.2.2⟩)
            (lem33_torusAdj_card_le x)
        have hcardR : ((Finset.univ.filter fun y : Torus d L => y ∈ W ∧ torusAdj x y).card : ℝ) ≤
            2 * (d : ℝ) := by exact_mod_cast hcard
        nlinarith [(hΓ_diag x).1]
      rw [hcomb] at hsum_le
      linarith
    have hmu_split :
        ∑ x : Torus d L, (Γ x x).re =
        (∑ x : Torus d L, if x ∉ W then (Γ x x).re else 0) + ∑ x ∈ W, (Γ x x).re := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Torus d L => x ∉ W)]
      congr 1
      · rw [Finset.sum_filter]
      · have : Finset.univ.filter (fun x : Torus d L => ¬ x ∉ W) = W := by ext x; simp
        rw [this]
    have hΓ_W_nonneg : 0 ≤ ∑ x ∈ W, (Γ x x).re :=
      Finset.sum_nonneg fun x _ => (hΓ_diag x).1
    have hmu_W : -(2 * (d : ℝ)) * ∑ x ∈ W, (Γ x x).re ≤ -μ * ∑ x ∈ W, (Γ x x).re := by
      nlinarith [(abs_le.mp hμ_abs).2]
    have h8du : 8 * (d : ℝ) / u ≤ 1 / 2 := by
      rw [div_le_iff₀ hu_pos]; linarith
    have hbc : (0 : ℝ) ≤ (bdryCard W : ℝ) := Nat.cast_nonneg _
    rw [hhop_split, hmu_split]
    have hcoeff : 0 ≤ u - 2 * (d : ℝ) - 2 * (d : ℝ) - u / 4 := by linarith
    nlinarith

private lemma lem33_single_W_spectral_bounds {d L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (μ : ℝ) (W : Finset (Torus d L)) (Γ : Matrix (Torus d L) (Torus d L) ℂ)
    (hΓ : IsOneParticleDM Γ) (lam : ℝ) (hlam : 0 < lam) :
    let N : ℝ := ((L ^ d : ℕ) : ℝ)
    let Ω : Finset (Torus d L) := Finset.univ \ W
    let G_W : Matrix (Torus d L) (Torus d L) ℂ := projMatrix Ω * Γ * projMatrix Ω
    let p_L0 : ℝ := (∑ k : Torus d L, max 0 (μ - dispersion d (torusMom L k))) / N
    let n_L : ℝ :=
      ((Finset.univ.filter fun k : Torus d L => dispersion d (torusMom L k) < μ).card : ℝ) / N
    let E_exc : ℝ :=
      ((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) * G_W).trace.re +
        p_L0 * (Ω.card : ℝ)
    0 ≤ E_exc ∧
    |Γ.trace.re - n_L * (Ω.card : ℝ)| ≤
      ((Finset.univ.filter fun k : Torus d L =>
          |dispersion d (torusMom L k) - μ| ≤ lam).card : ℝ) +
        (1 / lam) * E_exc + ∑ x ∈ W, (Γ x x).re := by
  intro N Ω G_W p_L0 n_L E_exc
  have hN_pos : 0 < N := Nat.cast_pos.mpr (pow_pos (NeZero.pos L) d)
  have hcard : (Fintype.card (Torus d L) : ℝ) = N := by
    simp [N, Fintype.card_pi, ZMod.card]
  let UF := lem33_fourierMatrix d L
  have hU1 : UFᴴ * UF = 1 := lem33_fourierMatrix_conjTranspose_mul d L
  have hU2 : UF * UFᴴ = 1 := lem33_fourierMatrix_mul_conjTranspose d L
  let M_W : Matrix (Torus d L) (Torus d L) ℂ := UFᴴ * G_W * UF
  let Q_W : Matrix (Torus d L) (Torus d L) ℂ := UFᴴ * projMatrix Ω * UF
  let e : Torus d L → ℝ := fun k => dispersion d (torusMom L k) - μ
  let q : ℝ := (Ω.card : ℝ) / N
  have hq_bounds : 0 ≤ q ∧ q ≤ 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos), ?_⟩
    rw [div_le_one hN_pos, ← hcard]
    exact_mod_cast Finset.card_le_univ Ω
  have hQ_diag : ∀ k : Torus d L, (Q_W k k).re = q := fun k =>
    lem33_fourier_proj_diag Ω k
  have hGW_psd : G_W.PosSemidef := by
    have h := hΓ.1.mul_mul_conjTranspose_same (projMatrix Ω)
    rwa [(lem33_projMatrix_isHermitian Ω).eq] at h
  have hPG_psd : (projMatrix Ω - G_W).PosSemidef := by
    have h := hΓ.2.mul_mul_conjTranspose_same (projMatrix Ω)
    rw [(lem33_projMatrix_isHermitian Ω).eq] at h
    have heq : projMatrix Ω * (1 - Γ) * projMatrix Ω = projMatrix Ω - G_W := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, lem33_projMatrix_mul_self Ω]
    rwa [heq] at h
  have hm_bounds : ∀ k : Torus d L, 0 ≤ (M_W k k).re ∧ (M_W k k).re ≤ q := by
    intro k
    have hM_psd : M_W.PosSemidef := hGW_psd.conjTranspose_mul_mul_same UF
    have hQM_psd : (Q_W - M_W).PosSemidef := by
      have h := hPG_psd.conjTranspose_mul_mul_same UF
      have heq : UFᴴ * (projMatrix Ω - G_W) * UF = Q_W - M_W := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
      rwa [heq] at h
    have h0 := lem33_posSemidef_diag_re_nonneg hM_psd k
    have h1 := lem33_posSemidef_diag_re_nonneg hQM_psd k
    simp only [Matrix.sub_apply, Complex.sub_re, hQ_diag k] at h1
    exact ⟨h0, by linarith⟩
  -- Spectral diagonalization of hoppingMatrix - μ • 1
  have hdiag : hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ) =
      UF * Matrix.diagonal (fun k => (e k : ℂ)) * UFᴴ := by
    have hH : hoppingMatrix d L =
        UF * Matrix.diagonal (fun k => (dispersion d (torusMom L k) : ℂ)) * UFᴴ := by
      calc hoppingMatrix d L = hoppingMatrix d L * (UF * UFᴴ) := by rw [hU2, Matrix.mul_one]
        _ = (hoppingMatrix d L * UF) * UFᴴ := by rw [Matrix.mul_assoc]
        _ = UF * Matrix.diagonal (fun k => (dispersion d (torusMom L k) : ℂ)) * UFᴴ := by
          rw [lem33_hoppingMatrix_mul_fourierMatrix hL]
    have hmu1 : (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ) =
        UF * Matrix.diagonal (fun _ : Torus d L => (μ : ℂ)) * UFᴴ := by
      have hdm : Matrix.diagonal (fun _ : Torus d L => (μ : ℂ)) =
          (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ) := by
        ext a b; by_cases h : a = b <;> simp [h]
      rw [hdm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU2]
    rw [hH, hmu1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext a b
    by_cases h : a = b
    · subst h; simp [e, Complex.ofReal_sub]
    · simp [h]
  have hE_eq : E_exc = ∑ k : Torus d L,
      (max 0 (e k) * (M_W k k).re + max 0 (-e k) * (q - (M_W k k).re)) := by
    have htr : ((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) *
        G_W).trace.re = ∑ k : Torus d L, e k * (M_W k k).re := by
      rw [hdiag]
      have hcyc : (UF * Matrix.diagonal (fun k => (e k : ℂ)) * UFᴴ * G_W).trace =
          (Matrix.diagonal (fun k => (e k : ℂ)) * M_W).trace := by
        calc (UF * Matrix.diagonal (fun k => (e k : ℂ)) * UFᴴ * G_W).trace
            = (UF * (Matrix.diagonal (fun k => (e k : ℂ)) * (UFᴴ * G_W))).trace := by
              simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal (fun k => (e k : ℂ)) * (UFᴴ * G_W) * UF).trace :=
              Matrix.trace_mul_comm _ _
          _ = (Matrix.diagonal (fun k => (e k : ℂ)) * M_W).trace := by
              simp only [M_W, Matrix.mul_assoc]
      rw [hcyc]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_sum,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hp_term : p_L0 * (Ω.card : ℝ) = ∑ k : Torus d L, max 0 (-e k) * q := by
      dsimp only [p_L0, q, e]
      rw [← Finset.sum_mul]
      have hneg : ∀ k : Torus d L, -(dispersion d (torusMom L k) - μ) =
          μ - dispersion d (torusMom L k) := fun _ => by ring
      simp_rw [hneg]
      ring
    dsimp only [E_exc]
    rw [htr, hp_term, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsplit : e k = max 0 (e k) - max 0 (-e k) := by
      by_cases hk : 0 ≤ e k
      · rw [max_eq_right hk, max_eq_left (by linarith)]; ring
      · push Not at hk; rw [max_eq_left (le_of_lt hk), max_eq_right (by linarith)]; ring
    have hmul : e k * (M_W k k).re = (max 0 (e k) - max 0 (-e k)) * (M_W k k).re := by
      rw [← hsplit]
    linarith
  have hE_nonneg : 0 ≤ E_exc := by
    rw [hE_eq]
    refine Finset.sum_nonneg fun k _ => ?_
    have hmk := hm_bounds k
    exact add_nonneg (mul_nonneg (le_max_left _ _) hmk.1)
      (mul_nonneg (le_max_left _ _) (sub_nonneg.mpr hmk.2))
  refine ⟨hE_nonneg, ?_⟩
  -- Express Γ.trace.re - n_L * Ω.card via M_W
  have hΓ_tr : Γ.trace.re = (∑ k : Torus d L, (M_W k k).re) + ∑ x ∈ W, (Γ x x).re := by
    have hM_tr : (∑ k : Torus d L, (M_W k k).re) = G_W.trace.re := by
      have hcyc : M_W.trace = G_W.trace := by
        dsimp only [M_W]
        rw [Matrix.trace_mul_cycle, hU2, Matrix.one_mul]
      rw [← hcyc]
      simp [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    have hGW_diag : G_W.trace.re = ∑ x ∈ Ω, (Γ x x).re := by
      simp only [Matrix.trace, Matrix.diag_apply, G_W, projMatrix, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Complex.re_sum]
      rw [← Finset.sum_subset (Finset.subset_univ Ω)]
      · refine Finset.sum_congr rfl fun x hx => by simp [hx]
      · intro x _ hx; simp [hx]
    rw [hM_tr, hGW_diag]
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    have hpart := Finset.sum_sdiff (Finset.subset_univ W) (f := fun x : Torus d L => (Γ x x).re)
    dsimp only [Ω]
    linarith
  have hnL_term : n_L * (Ω.card : ℝ) =
      ∑ k : Torus d L, if e k < 0 then q else 0 := by
    dsimp only [n_L, q]
    have hflt : (Finset.univ.filter fun k : Torus d L => dispersion d (torusMom L k) < μ) =
        (Finset.univ.filter fun k : Torus d L => e k < 0) := by
      ext k; simp [e, sub_neg]
    rw [hflt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  have hdiff_eq : Γ.trace.re - n_L * (Ω.card : ℝ) =
      (∑ k : Torus d L, if 0 ≤ e k then (M_W k k).re else -(q - (M_W k k).re)) +
        ∑ x ∈ W, (Γ x x).re := by
    rw [hΓ_tr, hnL_term]
    have hsub : (∑ k : Torus d L, (M_W k k).re) - (∑ k : Torus d L, if e k < 0 then q else 0) =
        ∑ k : Torus d L, if 0 ≤ e k then (M_W k k).re else -(q - (M_W k k).re) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : 0 ≤ e k
      · have hnot : ¬ e k < 0 := not_lt.mpr hk
        simp [hk, hnot]
      · have hlt : e k < 0 := lt_of_not_ge hk
        simp [hk, hlt]
    linarith
  have hW_nonneg : 0 ≤ ∑ x ∈ W, (Γ x x).re :=
    Finset.sum_nonneg fun x _ => (lem33_isOneParticleDM_diag_bounds hΓ x).1
  have hpt_cheb : ∀ k : Torus d L,
      |if 0 ≤ e k then (M_W k k).re else -(q - (M_W k k).re)| ≤
      (if |e k| ≤ lam then (1 : ℝ) else 0) +
        (1 / lam) * (max 0 (e k) * (M_W k k).re + max 0 (-e k) * (q - (M_W k k).re)) := by
    intro k
    have hmk := hm_bounds k
    by_cases hk : 0 ≤ e k
    · simp only [hk, ↓reduceIte, abs_of_nonneg hmk.1, max_eq_right hk,
        max_eq_left (show -e k ≤ 0 by linarith), zero_mul, add_zero]
      by_cases hw : |e k| ≤ lam
      · simp only [hw, ↓reduceIte]
        have hmk0 : 0 ≤ (M_W k k).re := hmk.1
        have h2 : 0 ≤ (1 / lam) * (e k * (M_W k k).re) := by positivity
        linarith [hmk.2, hq_bounds.2]
      · simp only [hw, ↓reduceIte, zero_add]
        push Not at hw
        rw [abs_of_nonneg hk] at hw
        have h1 : 1 ≤ e k / lam := (one_le_div hlam).mpr (le_of_lt hw)
        have h2 : (M_W k k).re ≤ (e k / lam) * (M_W k k).re := by nlinarith
        linarith [show (1 / lam) * (e k * (M_W k k).re) = (e k / lam) * (M_W k k).re by ring]
    · simp only [hk, ↓reduceIte, abs_neg, abs_of_nonneg (sub_nonneg.mpr hmk.2)]
      push Not at hk
      rw [max_eq_left (le_of_lt hk), max_eq_right (by linarith), zero_mul, zero_add]
      by_cases hw : |e k| ≤ lam
      · simp only [hw, ↓reduceIte]
        have h2 : 0 ≤ (1 / lam) * (-e k * (q - (M_W k k).re)) := by
          have : 0 ≤ -e k := by linarith
          have : 0 ≤ q - (M_W k k).re := sub_nonneg.mpr hmk.2
          positivity
        linarith [hmk.1, hq_bounds.2]
      · simp only [hw, ↓reduceIte, zero_add]
        push Not at hw
        rw [abs_of_neg hk] at hw
        have h1 : 1 ≤ (-e k) / lam := (one_le_div hlam).mpr (le_of_lt hw)
        have h2 : q - (M_W k k).re ≤ ((-e k) / lam) * (q - (M_W k k).re) := by
          nlinarith [sub_nonneg.mpr hmk.2]
        linarith [show (1 / lam) * (-e k * (q - (M_W k k).re)) =
          ((-e k) / lam) * (q - (M_W k k).re) by ring]
  have hsum_cheb :
      |∑ k : Torus d L, if 0 ≤ e k then (M_W k k).re else -(q - (M_W k k).re)| ≤
      ((Finset.univ.filter fun k : Torus d L =>
          |dispersion d (torusMom L k) - μ| ≤ lam).card : ℝ) + (1 / lam) * E_exc := by
    calc |∑ k : Torus d L, if 0 ≤ e k then (M_W k k).re else -(q - (M_W k k).re)|
        ≤ ∑ k : Torus d L, |if 0 ≤ e k then (M_W k k).re else -(q - (M_W k k).re)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Torus d L, ((if |e k| ≤ lam then (1 : ℝ) else 0) +
            (1 / lam) * (max 0 (e k) * (M_W k k).re + max 0 (-e k) * (q - (M_W k k).re))) :=
          Finset.sum_le_sum fun k _ => hpt_cheb k
      _ = (∑ k : Torus d L, if |e k| ≤ lam then (1 : ℝ) else 0) + (1 / lam) * E_exc := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hE_eq]
      _ = ((Finset.univ.filter fun k : Torus d L =>
            |dispersion d (torusMom L k) - μ| ≤ lam).card : ℝ) + (1 / lam) * E_exc := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hdiff_eq]
  calc |(∑ k : Torus d L, if 0 ≤ e k then (M_W k k).re else -(q - (M_W k k).re)) +
          ∑ x ∈ W, (Γ x x).re|
      ≤ |∑ k : Torus d L, if 0 ≤ e k then (M_W k k).re else -(q - (M_W k k).re)| +
          |∑ x ∈ W, (Γ x x).re| := abs_add_le _ _
    _ = |∑ k : Torus d L, if 0 ≤ e k then (M_W k k).re else -(q - (M_W k k).re)| +
          ∑ x ∈ W, (Γ x x).re := by rw [abs_of_nonneg hW_nonneg]
    _ ≤ _ := by linarith [hsum_cheb]

private lemma lem33_enlarge_compact {d : ℕ} (K : Set ℝ) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ))) :
    ∃ (K' : Set ℝ) (δ : ℝ),
      IsCompact K' ∧ K' ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ)) ∧
      K ⊆ K' ∧ 0 < δ ∧ ∀ μ ∈ K, Set.Ioo (μ - δ) (μ + δ) ⊆ K' := by
  by_cases hne : K.Nonempty
  · obtain ⟨a, ha_mem, ha_min⟩ := hK_comp.exists_isMinOn hne continuousOn_id
    obtain ⟨b, hb_mem, hb_max⟩ := hK_comp.exists_isMaxOn hne continuousOn_id
    have ha_Ioo := hK_sub ha_mem
    have hb_Ioo := hK_sub hb_mem
    set δ : ℝ := min (a - -(2 * (d : ℝ))) (2 * (d : ℝ) - b) / 2
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      have h1 : 0 < a - -(2 * (d : ℝ)) := by linarith [ha_Ioo.1]
      have h2 : 0 < 2 * (d : ℝ) - b := by linarith [hb_Ioo.2]
      exact half_pos (lt_min h1 h2)
    refine ⟨Set.Icc (a - δ) (b + δ), δ, isCompact_Icc, ?_, ?_, hδ_pos, ?_⟩
    · intro x hx
      have h1 : δ ≤ (a - -(2 * (d : ℝ))) / 2 :=
        div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have h2 : δ ≤ (2 * (d : ℝ) - b) / 2 :=
        div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      exact ⟨by linarith [hx.1, ha_Ioo.1], by linarith [hx.2, hb_Ioo.2]⟩
    · intro μ hμ
      have ha_le : a ≤ μ := ha_min hμ
      have hb_ge : μ ≤ b := hb_max hμ
      exact ⟨by linarith [hδ_pos], by linarith [hδ_pos]⟩
    · intro μ hμ x hx
      have ha_le : a ≤ μ := ha_min hμ
      have hb_ge : μ ≤ b := hb_max hμ
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨∅, 1, isCompact_empty, Set.empty_subset _, Set.Subset.rfl, zero_lt_one,
      fun _ h => h.elim⟩

private lemma lem33_finite_density_bound {d L : ℕ} [NeZero L] (hd : 2 ≤ d) (hL3 : 3 ≤ L)
    (c_star U₁ C_ap : ℝ) (hc_star : 0 < c_star) (hU₁_pos : 0 < U₁)
    (μ' μh' : ℝ) (hμ'_abs : |μ'| ≤ 2 * (d : ℝ))
    (U : Repulsion) (hU_16_ge : U.ge (16 * (d : ℝ)))
    (T : ℝ) (hT : 0 < T) (lam ε ω_lam : ℝ) (hlam_pos : 0 < lam) (hε : 0 < ε)
    (fL : State d L U)
    (hfL_min : freeEnergyFunc d L U T μ' μh' fL =
      -finitePressure d L U T μ' μh' * ((L ^ d : ℕ) : ℝ))
    (uPen : ℝ) (huPen_nn : 0 ≤ uPen)
    (huPen_Wocc : (U₁ / 2) * (∑ W : Finset (Torus d L), fL.heavyLaw W *
      ∑ x ∈ W, (fL.dm W x x).re) ≤ uPen)
    (hap :
      (-freePressureZero d μ' * (1 - heavyDensityFinite fL) * ((L ^ d : ℕ) : ℝ) -
          μh' * heavyDensityFinite fL * ((L ^ d : ℕ) : ℝ) +
          (1 / 2 : ℝ) * c_star *
            (∑ W : Finset (Torus d L), fL.heavyLaw W * (bdryCard W : ℝ)) +
          uPen - 2 * T * Real.log 2 * ((L ^ d : ℕ) : ℝ) - C_ap * ((L ^ (d - 1) : ℕ) : ℝ)) ≤
        freeEnergyFunc d L U T μ' μh' fL)
    (hfp_lo : freePressureZero d μ' - ε ≤ freePressureL d L T μ')
    (hriem_err : |(((Finset.univ.filter fun k : Torus d L =>
        dispersion d (torusMom L k) < μ').card : ℝ) / ((L ^ d : ℕ) : ℝ)) -
      freeDensity d μ'| ≤ ε)
    (hwin : (((Finset.univ.filter fun k : Torus d L =>
        |dispersion d (torusMom L k) - μ'| ≤ lam).card : ℝ) / ((L ^ d : ℕ) : ℝ)) ≤
      ω_lam + ε)
    (hLrat : C_ap * ((L ^ (d - 1) : ℕ) : ℝ) / ((L ^ d : ℕ) : ℝ) ≤ ε) :
    |elecDensityFinite fL - (1 - heavyDensityFinite fL) * freeDensity d μ'| ≤
      ω_lam + (((1 / lam) * (1 + 1 / c_star) + 2 / U₁) * (2 * Real.log 2)) * T +
        ε * (2 + 2 / (lam * c_star) + 4 / U₁) := by
  set N : ℝ := ((L ^ d : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (pow_pos (NeZero.pos L) d)
  have hcard : (Fintype.card (Torus d L) : ℝ) = N := by
    simp [N, Fintype.card_pi, ZMod.card]
  set gL : ℝ := heavyDensityFinite fL
  have hgL_mem : gL ∈ Set.Icc (0 : ℝ) 1 := lem33_heavyDensityFinite_mem fL
  -- Step A: Upper bound on freeEnergyFunc fL via finite-volume lower bounds on P_L
  have hP_lo1 := lem33_freePressureL_le_finitePressure (d := d) hL3 U T hT μ' μh'
  have hP_lo2 := lem33_muh_le_finitePressure (d := d) hL3 U T hT μ' μh'
  have hP_conv : (1 - gL) * freePressureL d L T μ' + gL * μh' ≤
      finitePressure d L U T μ' μh' := by
    have h1 := mul_le_mul_of_nonneg_left hP_lo1 (sub_nonneg.mpr hgL_mem.2)
    have h2 := mul_le_mul_of_nonneg_left hP_lo2 hgL_mem.1
    linarith
  have hF_le_pL : freeEnergyFunc d L U T μ' μh' fL ≤
      -(1 - gL) * freePressureL d L T μ' * N - gL * μh' * N := by
    rw [hfL_min]
    have := mul_le_mul_of_nonneg_right hP_conv (le_of_lt hN_pos)
    linarith
  -- Step B: Bounds on E[#∂W]/N and E[∑_{x∈W} Γ_W(x,x)]/N from apriori_freeEnergy_lower
  set E_bdry : ℝ := ∑ W : Finset (Torus d L), fL.heavyLaw W * (bdryCard W : ℝ)
  set E_Wocc : ℝ := ∑ W : Finset (Torus d L), fL.heavyLaw W * ∑ x ∈ W, (fL.dm W x x).re
  have hE_bdry_nn : 0 ≤ E_bdry :=
    Finset.sum_nonneg fun W _ => mul_nonneg (fL.heavyLaw_nonneg W) (Nat.cast_nonneg _)
  have hrat_mul : C_ap * ((L ^ (d - 1) : ℕ) : ℝ) ≤ ε * N :=
    (div_le_iff₀ hN_pos).mp hLrat
  have h1mg_fp : (1 - gL) * (freePressureZero d μ' - ε) ≤
      (1 - gL) * freePressureL d L T μ' :=
    mul_le_mul_of_nonneg_left hfp_lo (sub_nonneg.mpr hgL_mem.2)
  have h1mg_eps : (1 - gL) * ε ≤ ε := by nlinarith [hgL_mem.1, hgL_mem.2]
  have hstep1 : -(1 - gL) * freePressureL d L T μ' * N ≤
      -freePressureZero d μ' * (1 - gL) * N + ε * N := by
    have := mul_le_mul_of_nonneg_right h1mg_fp (le_of_lt hN_pos)
    have := mul_le_mul_of_nonneg_right h1mg_eps (le_of_lt hN_pos)
    linarith
  have hap_comb : (1 / 2 : ℝ) * c_star * E_bdry + uPen ≤
      (2 * T * Real.log 2 + 2 * ε) * N := by
    linarith [hap, hF_le_pL, hstep1, hrat_mul]
  have hbdry_div : E_bdry / N ≤ (2 / c_star) * (2 * T * Real.log 2 + 2 * ε) := by
    have h1 : (1 / 2 : ℝ) * c_star * E_bdry ≤ (2 * T * Real.log 2 + 2 * ε) * N := by linarith
    rw [div_le_iff₀ hN_pos]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / c_star)
    have hsimp : (2 / c_star) * ((1 / 2 : ℝ) * c_star * E_bdry) = E_bdry := by
      field_simp [ne_of_gt hc_star]
    linarith
  have hWocc_div : E_Wocc / N ≤ (2 / U₁) * (2 * T * Real.log 2 + 2 * ε) := by
    have hbdry_c : 0 ≤ (1 / 2 : ℝ) * c_star * E_bdry := by positivity
    have h1 : (U₁ / 2) * E_Wocc ≤ (2 * T * Real.log 2 + 2 * ε) * N := by linarith
    rw [div_le_iff₀ hN_pos]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / U₁)
    have hsimp : (2 / U₁) * ((U₁ / 2) * E_Wocc) = E_Wocc := by
      field_simp [ne_of_gt hU₁_pos]
    linarith
  -- Step C: Spectral excess energy bound E[E_exc] / N ≤ 2 T log 2 + (1/2) (E_bdry / N)
  set p_L0 : ℝ :=
    (∑ k : Torus d L, max 0 (μ' - dispersion d (torusMom L k))) / N
  set n_L : ℝ :=
    ((Finset.univ.filter fun k : Torus d L =>
        dispersion d (torusMom L k) < μ').card : ℝ) / N
  let E_excW : Finset (Torus d L) → ℝ := fun W =>
    let Ω := Finset.univ \ W
    let G_W := projMatrix Ω * fL.dm W * projMatrix Ω
    ((hoppingMatrix d L - (μ' : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) *
      G_W).trace.re + p_L0 * (Ω.card : ℝ)
  set E_exc_avg : ℝ := ∑ W : Finset (Torus d L), fL.heavyLaw W * E_excW W
  have hOm_card : ∀ W : Finset (Torus d L), ((Finset.univ \ W).card : ℝ) = N - (W.card : ℝ) := by
    intro W
    have hsum_c : (Finset.univ \ W).card + W.card = Fintype.card (Torus d L) := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset (Finset.subset_univ W), Finset.card_univ]
    have hsum_R : ((Finset.univ \ W).card : ℝ) + (W.card : ℝ) = N := by
      rw [← hcard]; exact_mod_cast hsum_c
    linarith
  have hsum_W : ∑ W : Finset (Torus d L), fL.heavyLaw W * (W.card : ℝ) = gL * N :=
    (div_mul_cancel₀ _ (ne_of_gt hN_pos)).symm
  have hE_exc_bound : E_exc_avg / N ≤ 2 * T * Real.log 2 + (1 / 2 : ℝ) * (E_bdry / N) := by
    have hsh : shannonEnt fL.heavyLaw ≤ N * Real.log 2 := by
      have hb := (shannonEnt_bounds fL.heavyLaw fL.heavyLaw_nonneg fL.heavyLaw_sum
        Finset.univ).2
      have hm : marginalLaw fL.heavyLaw Finset.univ = fL.heavyLaw := by
        ext A; unfold marginalLaw; simp
      rw [hm, Finset.card_univ, hcard] at hb
      exact hb
    have hsingle : ∀ W : Finset (Torus d L),
        E_excW W - p_L0 * (N - (W.card : ℝ)) - μh' * (W.card : ℝ) -
          (1 / 2 : ℝ) * (bdryCard W : ℝ) - T * Real.log 2 * N ≤
        elecEnergy U μ' W (fL.dm W) - T * trBinEnt (fL.dm W) - μh' * (W.card : ℝ) := by
      intro W
      have hdec := lem33_elecEnergy_decouple hd μ' hμ'_abs U hU_16_ge W (fL.dm W)
        (fL.dm_admissible W)
      dsimp only at hdec
      have hent : trBinEnt (fL.dm W) ≤ N * Real.log 2 := by
        have h := lem33_trBinEnt_le_card_log_two (fL.dm_admissible W).1
        rwa [hcard] at h
      have hTent : T * trBinEnt (fL.dm W) ≤ T * Real.log 2 * N := by
        have := mul_le_mul_of_nonneg_left hent (le_of_lt hT); linarith
      dsimp only [E_excW]
      rw [hOm_card W]
      linarith
    have havg := Finset.sum_le_sum fun W (_ : W ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hsingle W) (fL.heavyLaw_nonneg W)
    have hsum_compl : ∑ W : Finset (Torus d L), fL.heavyLaw W * (N - (W.card : ℝ)) =
        (1 - gL) * N := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, fL.heavyLaw_sum,
        one_mul, hsum_W]
      ring
    have havg_lhs :
        ∑ W : Finset (Torus d L), fL.heavyLaw W *
          (E_excW W - p_L0 * (N - (W.card : ℝ)) - μh' * (W.card : ℝ) -
            (1 / 2 : ℝ) * (bdryCard W : ℝ) - T * Real.log 2 * N) =
        E_exc_avg - p_L0 * (1 - gL) * N - μh' * gL * N - (1 / 2 : ℝ) * E_bdry -
          T * Real.log 2 * N := by
      have hpt : ∀ W : Finset (Torus d L),
          fL.heavyLaw W * (E_excW W - p_L0 * (N - (W.card : ℝ)) - μh' * (W.card : ℝ) -
            (1 / 2 : ℝ) * (bdryCard W : ℝ) - T * Real.log 2 * N) =
          fL.heavyLaw W * E_excW W - p_L0 * (fL.heavyLaw W * (N - (W.card : ℝ))) -
            μh' * (fL.heavyLaw W * (W.card : ℝ)) -
            (1 / 2 : ℝ) * (fL.heavyLaw W * (bdryCard W : ℝ)) -
            fL.heavyLaw W * (T * Real.log 2 * N) := fun _ => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        fL.heavyLaw_sum, one_mul, hsum_compl, hsum_W]
      dsimp only [E_exc_avg, E_bdry]
      ring
    rw [havg_lhs] at havg
    have hTsh : T * shannonEnt fL.heavyLaw ≤ T * Real.log 2 * N := by
      have := mul_le_mul_of_nonneg_left hsh (le_of_lt hT); linarith
    have hp0_le : p_L0 ≤ freePressureL d L T μ' :=
      lem33_freePressureZeroL_le_freePressureL T hT μ'
    have hF_le_pL0 : freeEnergyFunc d L U T μ' μh' fL ≤
        -p_L0 * (1 - gL) * N - μh' * gL * N := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp0_le (sub_nonneg.mpr hgL_mem.2)) (le_of_lt hN_pos)
      linarith [hF_le_pL]
    have hE_le : E_exc_avg ≤ 2 * T * Real.log 2 * N + (1 / 2 : ℝ) * E_bdry := by
      unfold freeEnergyFunc at hF_le_pL0
      linarith
    rw [div_le_iff₀ hN_pos]
    have : (2 * T * Real.log 2 + (1 / 2 : ℝ) * (E_bdry / N)) * N =
        2 * T * Real.log 2 * N + (1 / 2 : ℝ) * E_bdry := by
      field_simp [ne_of_gt hN_pos]
    linarith
  -- Step D: Combine per-W Chebyshev bound with Riemann sum + window bound
  set winCard : ℝ :=
    ((Finset.univ.filter fun k : Torus d L =>
        |dispersion d (torusMom L k) - μ'| ≤ lam).card : ℝ)
  have hdens_nL : |elecDensityFinite fL - (1 - gL) * n_L| ≤
      winCard / N + (1 / lam) * (E_exc_avg / N) + E_Wocc / N := by
    have hnum : elecDensityFinite fL - (1 - gL) * n_L =
        (∑ W : Finset (Torus d L), fL.heavyLaw W *
          ((fL.dm W).trace.re - n_L * ((Finset.univ \ W).card : ℝ))) / N := by
      have hsum_Om : ∑ W : Finset (Torus d L),
          fL.heavyLaw W * (n_L * ((Finset.univ \ W).card : ℝ)) =
          (1 - gL) * n_L * N := by
        simp_rw [hOm_card]
        have hpt : ∀ W : Finset (Torus d L),
            fL.heavyLaw W * (n_L * (N - (W.card : ℝ))) =
            n_L * (fL.heavyLaw W * N - fL.heavyLaw W * (W.card : ℝ)) := fun _ => by ring
        simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
          fL.heavyLaw_sum, one_mul, hsum_W]
        ring
      unfold elecDensityFinite
      have hsub_num : ∑ W : Finset (Torus d L), fL.heavyLaw W *
          ((fL.dm W).trace.re - n_L * ((Finset.univ \ W).card : ℝ)) =
          (∑ W : Finset (Torus d L), fL.heavyLaw W * (fL.dm W).trace.re) -
            (1 - gL) * n_L * N := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hsum_Om]
      rw [hsub_num, sub_div, mul_div_cancel_right₀ _ (ne_of_gt hN_pos)]
    rw [hnum, abs_div, abs_of_pos hN_pos]
    have hnum_le :
        |∑ W : Finset (Torus d L), fL.heavyLaw W *
          ((fL.dm W).trace.re - n_L * ((Finset.univ \ W).card : ℝ))| ≤
        winCard + (1 / lam) * E_exc_avg + E_Wocc := by
      calc |∑ W : Finset (Torus d L), fL.heavyLaw W *
              ((fL.dm W).trace.re - n_L * ((Finset.univ \ W).card : ℝ))|
          ≤ ∑ W : Finset (Torus d L), |fL.heavyLaw W *
              ((fL.dm W).trace.re - n_L * ((Finset.univ \ W).card : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ W : Finset (Torus d L), fL.heavyLaw W *
              |(fL.dm W).trace.re - n_L * ((Finset.univ \ W).card : ℝ)| := by
            refine Finset.sum_congr rfl fun W _ => ?_
            rw [abs_mul, abs_of_nonneg (fL.heavyLaw_nonneg W)]
        _ ≤ ∑ W : Finset (Torus d L), fL.heavyLaw W *
              (winCard + (1 / lam) * E_excW W + ∑ x ∈ W, (fL.dm W x x).re) := by
            refine Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left ?_
              (fL.heavyLaw_nonneg W)
            exact (lem33_single_W_spectral_bounds hL3 μ' W (fL.dm W)
              (fL.dm_admissible W).1 lam hlam_pos).2
        _ = winCard + (1 / lam) * E_exc_avg + E_Wocc := by
            have hpt : ∀ W : Finset (Torus d L),
                fL.heavyLaw W *
                  (winCard + (1 / lam) * E_excW W + ∑ x ∈ W, (fL.dm W x x).re) =
                fL.heavyLaw W * winCard + (1 / lam) * (fL.heavyLaw W * E_excW W) +
                  fL.heavyLaw W * ∑ x ∈ W, (fL.dm W x x).re := fun _ => by ring
            simp_rw [hpt]
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
              fL.heavyLaw_sum, one_mul, ← Finset.mul_sum]
    have hdiv := div_le_div_of_nonneg_right hnum_le (le_of_lt hN_pos)
    have hrhs : (winCard + (1 / lam) * E_exc_avg + E_Wocc) / N =
        winCard / N + (1 / lam) * (E_exc_avg / N) + E_Wocc / N := by
      field_simp [ne_of_gt hN_pos]
    linarith
  have htri : |elecDensityFinite fL - (1 - gL) * freeDensity d μ'| ≤
      |elecDensityFinite fL - (1 - gL) * n_L| + |n_L - freeDensity d μ'| := by
    have hsplit : elecDensityFinite fL - (1 - gL) * freeDensity d μ' =
        (elecDensityFinite fL - (1 - gL) * n_L) + (1 - gL) * (n_L - freeDensity d μ') := by
      ring
    rw [hsplit]
    have h1 := abs_add_le (elecDensityFinite fL - (1 - gL) * n_L)
      ((1 - gL) * (n_L - freeDensity d μ'))
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hgL_mem.2)] at h1
    have h2 : (1 - gL) * |n_L - freeDensity d μ'| ≤ |n_L - freeDensity d μ'| := by
      nlinarith [hgL_mem.1, abs_nonneg (n_L - freeDensity d μ')]
    linarith
  have hE_exc_full : E_exc_avg / N ≤
      2 * T * Real.log 2 + (1 / c_star) * (2 * T * Real.log 2 + 2 * ε) := by
    have : (1 / 2 : ℝ) * ((2 / c_star) * (2 * T * Real.log 2 + 2 * ε)) =
        (1 / c_star) * (2 * T * Real.log 2 + 2 * ε) := by ring
    linarith [hE_exc_bound, hbdry_div]
  have h1lam_mul : (1 / lam) * (E_exc_avg / N) ≤
      (1 / lam) * (2 * T * Real.log 2 + (1 / c_star) * (2 * T * Real.log 2 + 2 * ε)) :=
    mul_le_mul_of_nonneg_left hE_exc_full (by positivity)
  have halg : ω_lam + ε +
      (1 / lam) * (2 * T * Real.log 2 + (1 / c_star) * (2 * T * Real.log 2 + 2 * ε)) +
      (2 / U₁) * (2 * T * Real.log 2 + 2 * ε) + ε =
      ω_lam + (((1 / lam) * (1 + 1 / c_star) + 2 / U₁) * (2 * Real.log 2)) * T +
        ε * (2 + 2 / (lam * c_star) + 4 / U₁) := by
    field_simp [ne_of_gt hlam_pos, ne_of_gt hc_star, ne_of_gt hU₁_pos]
    ring
  linarith [htri, hdens_nL, hwin, hriem_err, h1lam_mul, hWocc_div]

-- END LEMMA 3.3 HELPERS

/-- **Lemma 3.3 (Densities).** Given `ConvexAnalysisInput`, `InfiniteSystemInput` family,
    `d ≥ 2`, compact `K ⊆ (-2d, 2d)`, there exists `U₁ > 0` depending only on `d, K`, and for
    every `ν' > 0` there exists `T₁ > 0` depending only on `d, K, ν'`, such that for `μ ∈ K`,
    `μ_h : ℝ`, `U ≥ U₁`, `0 < T ≤ T₁`: (a) `max(p_0(μ), μ_h) ≤ P ≤ max(p_0(μ), μ_h) + ν'`;
    (b) every supporting-plane slope `(r_e, r_h)` of `P` at `(μ, μ_h)` satisfies
    `|r_e - (1 - r_h) n(μ)| ≤ ν'`. -/
theorem lemma_3_3 (d : ℕ) (hd : 2 ≤ d) (K : Set ℝ) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ)))
    (hConv : ConvexAnalysisInput)
    (sys : ∀ (U : Repulsion) (T : ℝ) (hT : 0 < T), InfiniteSystemInput d U T hT) :
    ∃ U₁ : ℝ, 0 < U₁ ∧
      ∀ ν' : ℝ, 0 < ν' → ∃ T₁ : ℝ, 0 < T₁ ∧
        ∀ μ ∈ K, ∀ (μh : ℝ) (U : Repulsion), U.ge U₁ →
          ∀ (T : ℝ) (_hT : 0 < T), T ≤ T₁ →
            (max (freePressureZero d μ) μh ≤ pressure d U T μ μh ∧
              pressure d U T μ μh ≤ max (freePressureZero d μ) μh + ν') ∧
            (∀ r_e r_h : ℝ,
              IsSubgrad2 (fun p : ℝ × ℝ => pressure d U T p.1 p.2) (μ, μh) (r_e, r_h) →
              |r_e - (1 - r_h) * freeDensity d μ| ≤ ν') := by
  obtain ⟨K', δ, hK'_comp, hK'_sub, hKK', hδ_pos, hK_nbhd⟩ :=
    lem33_enlarge_compact K hK_comp hK_sub
  obtain ⟨c_star, U_ap, C_ap, hc_star, hU_ap, hC_ap, hapriori⟩ :=
    apriori_freeEnergy_lower d hd K' hK'_comp hK'_sub
  obtain ⟨ω, hω_tendsto, hω_bound⟩ := torus_band_window_bound d hd
  have hriem := torus_free_band_riemann_convergence d hd K' hK'_comp hK'_sub
  have hfpL := freePressureL_bounds d hd K' hK'_comp hK'_sub
  have hn_cont : Continuous (freeDensity d) := (free_band_properties d hd).1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set U₁ : ℝ := max U_ap (16 * (d : ℝ))
  have hU₁_pos : 0 < U₁ := lt_of_lt_of_le hU_ap (le_max_left _ _)
  refine ⟨U₁, hU₁_pos, fun ν' hν' => ?_⟩
  -- Pick λ > 0 so ω λ ≤ ν' / 2
  rw [Metric.tendsto_nhdsWithin_nhds] at hω_tendsto
  obtain ⟨δ_lam, hδ_lam, hlam_prop⟩ := hω_tendsto (ν' / 2) (half_pos hν')
  set lam : ℝ := δ_lam / 2
  have hlam_pos : 0 < lam := half_pos hδ_lam
  have hω_le : ω lam ≤ ν' / 2 := by
    have h := hlam_prop (show lam ∈ Set.Ioi (0 : ℝ) from hlam_pos) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos]; dsimp only [lam]; linarith)
    rw [Real.dist_eq, sub_zero] at h
    exact le_of_lt (lt_of_le_of_lt (le_abs_self _) h)
  set C_T : ℝ := ((1 / lam) * (1 + 1 / c_star) + 2 / U₁) * (2 * Real.log 2)
  have hCT_pos : 0 < C_T := by positivity
  set T₁ : ℝ := min (ν' / (2 * Real.log 2)) (ν' / (2 * C_T))
  have hT₁_pos : 0 < T₁ := lt_min (by positivity) (by positivity)
  refine ⟨T₁, hT₁_pos, fun μ hμ μh U hU T hT hTle => ?_⟩
  have hU_ap_ge : U.ge U_ap := by
    cases U with
    | finite u => exact le_trans (le_max_left _ _) hU
    | infinite => trivial
  have hU_16_ge : U.ge (16 * (d : ℝ)) := by
    cases U with
    | finite u => exact le_trans (le_max_right _ _) hU
    | infinite => trivial
  have h2Tlog2 : 2 * T * Real.log 2 ≤ ν' := by
    have hle1 : T ≤ ν' / (2 * Real.log 2) := le_trans hTle (min_le_left _ _)
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)).mp hle1
    linarith
  have hCT_T : C_T * T ≤ ν' / 2 := by
    have hle2 : T ≤ ν' / (2 * C_T) := le_trans hTle (min_le_right _ _)
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C_T)).mp hle2
    linarith
  -- Helper: L^{d-1} / L^d = 1 / L → 0
  have hratio_zero : Filter.Tendsto
      (fun L : ℕ => C_ap * ((L ^ (d - 1) : ℕ) : ℝ) / ((L ^ d : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun L : ℕ => C_ap / (L : ℝ)) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hpow : L ^ d = L ^ (d - 1) * L := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    rw [hpow, Nat.cast_mul]
    have hpow_ne : ((L ^ (d - 1) : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hpow_ne, ne_of_gt hLpos]
  constructor
  · -- Part (a): max(p_0(μ), μh) ≤ P ≤ max(p_0(μ), μh) + ν'
    have hμ' : μ ∈ K' := hKK' hμ
    have hlimP := (sys U T hT).pressure_tendsto μ μh
    constructor
    · -- Lower bound: max(p_0(μ), μh) ≤ P
      apply max_le
      · -- p_0(μ) ≤ P
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hlo : ∀ᶠ L : ℕ in Filter.atTop,
            freePressureZero d μ - ε ≤ finitePressureNat d L U T μ μh := by
          filter_upwards [Filter.eventually_ge_atTop 3, hfpL ε hε] with L hL3 hLfp
          have : NeZero L := neZeroOfThreeLe hL3
          have h1 := (hLfp hL3 μ hμ' T hT).1
          have h2 := lem33_freePressureL_le_finitePressure (d := d) hL3 U T hT μ μh
          simp only [finitePressureNat, hL3, ↓reduceDIte]
          linarith
        have hle := ge_of_tendsto hlimP hlo
        linarith
      · -- μh ≤ P
        have hlo : ∀ᶠ L : ℕ in Filter.atTop, μh ≤ finitePressureNat d L U T μ μh := by
          filter_upwards [Filter.eventually_ge_atTop 3] with L hL3
          have : NeZero L := neZeroOfThreeLe hL3
          simp only [finitePressureNat, hL3, ↓reduceDIte]
          exact lem33_muh_le_finitePressure hL3 U T hT μ μh
        exact ge_of_tendsto hlimP hlo
    · -- Upper bound: P ≤ max(p_0(μ), μh) + ν'
      have hhi_lim : Filter.Tendsto
          (fun L : ℕ => max (freePressureZero d μ) μh + 2 * T * Real.log 2 +
            C_ap * ((L ^ (d - 1) : ℕ) : ℝ) / ((L ^ d : ℕ) : ℝ))
          Filter.atTop (nhds (max (freePressureZero d μ) μh + 2 * T * Real.log 2)) := by
        simpa using tendsto_const_nhds.add hratio_zero
      have hhi : ∀ᶠ L : ℕ in Filter.atTop,
          finitePressureNat d L U T μ μh ≤
            max (freePressureZero d μ) μh + 2 * T * Real.log 2 +
              C_ap * ((L ^ (d - 1) : ℕ) : ℝ) / ((L ^ d : ℕ) : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 3] with L hL3
        have : NeZero L := neZeroOfThreeLe hL3
        have hN_pos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos L) d)
        obtain ⟨fL, hfL_min, _⟩ := exists_finitePressure_minimizer (d := d) hL3 U T hT μ μh
        have hap := hapriori μ hμ' μh U hU_ap_ge T hT L hL3 fL
        dsimp only at hap
        rw [hfL_min] at hap
        have hg := lem33_heavyDensityFinite_mem fL
        have hbdry_nn : 0 ≤ ∑ W : Finset (Torus d L), fL.heavyLaw W * (bdryCard W : ℝ) :=
          Finset.sum_nonneg fun W _ => mul_nonneg (fL.heavyLaw_nonneg W) (Nat.cast_nonneg _)
        have huPen_nn : 0 ≤ (match U with
            | .finite u => (u / 2) * ∑ W : Finset (Torus d L), fL.heavyLaw W *
                ∑ x ∈ W, (fL.dm W x x).re
            | .infinite => 0) := by
          cases U with
          | infinite => exact le_rfl
          | finite u =>
            have hu_pos : 0 < u := lt_of_lt_of_le hU₁_pos hU
            refine mul_nonneg (by positivity) (Finset.sum_nonneg fun W _ =>
              mul_nonneg (fL.heavyLaw_nonneg W) (Finset.sum_nonneg fun x _ =>
                (lem33_isOneParticleDM_diag_bounds (fL.dm_admissible W).1 x).1))
        have hconv_max : freePressureZero d μ * (1 - heavyDensityFinite fL) +
            μh * heavyDensityFinite fL ≤ max (freePressureZero d μ) μh := by
          have h1 : freePressureZero d μ * (1 - heavyDensityFinite fL) ≤
              max (freePressureZero d μ) μh * (1 - heavyDensityFinite fL) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hg.2)
          have h2 : μh * heavyDensityFinite fL ≤
              max (freePressureZero d μ) μh * heavyDensityFinite fL :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hg.1
          linarith
        have hmul_max : (freePressureZero d μ * (1 - heavyDensityFinite fL) +
            μh * heavyDensityFinite fL) * ((L ^ d : ℕ) : ℝ) ≤
            max (freePressureZero d μ) μh * ((L ^ d : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hconv_max (le_of_lt hN_pos)
        have hPmul : finitePressure d L U T μ μh * ((L ^ d : ℕ) : ℝ) ≤
            (max (freePressureZero d μ) μh + 2 * T * Real.log 2) * ((L ^ d : ℕ) : ℝ) +
              C_ap * ((L ^ (d - 1) : ℕ) : ℝ) := by
          cases U with
          | infinite =>
            dsimp only at hap
            nlinarith [hap, hbdry_nn, hc_star, hmul_max]
          | finite u =>
            dsimp only at hap huPen_nn
            nlinarith [hap, hbdry_nn, huPen_nn, hc_star, hmul_max]
        simp only [finitePressureNat, hL3, ↓reduceDIte]
        have hdiv := (le_div_iff₀ hN_pos).mpr hPmul
        have hrhs : ((max (freePressureZero d μ) μh + 2 * T * Real.log 2) * ((L ^ d : ℕ) : ℝ) +
            C_ap * ((L ^ (d - 1) : ℕ) : ℝ)) / ((L ^ d : ℕ) : ℝ) =
            max (freePressureZero d μ) μh + 2 * T * Real.log 2 +
              C_ap * ((L ^ (d - 1) : ℕ) : ℝ) / ((L ^ d : ℕ) : ℝ) := by
          rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hN_pos)]
        linarith
      have hle := le_of_tendsto_of_tendsto hlimP hhi_lim hhi
      linarith
  · -- Part (b): subgradient density relation
    -- First prove it at every differentiability point (μ', μh') with μ' ∈ K'
    have hdiff_bound : ∀ (μ' μh' r_e r_h : ℝ), μ' ∈ K' →
        HasFDerivAt (fun p : ℝ × ℝ => pressure d U T p.1 p.2)
          (r_e • ContinuousLinearMap.fst ℝ ℝ ℝ + r_h • ContinuousLinearMap.snd ℝ ℝ ℝ) (μ', μh') →
        |r_e - (1 - r_h) * freeDensity d μ'| ≤ ν' := by
      intro μ' μh' r_e r_h hμ' hderiv
      have hμ'_abs : |μ'| ≤ 2 * (d : ℝ) :=
        abs_le.mpr ⟨le_of_lt (hK'_sub hμ').1, le_of_lt (hK'_sub hμ').2⟩
      -- Choose a minimizer f_L for each L ≥ 3
      let getMin : ∀ (L : ℕ) (hL : 3 ≤ L),
          letI : NeZero L := neZeroOfThreeLe hL
          {f : State d L U //
            freeEnergyFunc d L U T μ' μh' f = -finitePressure d L U T μ' μh' * ((L ^ d : ℕ) : ℝ)} :=
        fun L hL =>
          letI : NeZero L := neZeroOfThreeLe hL
          ⟨(exists_finitePressure_minimizer (d := d) hL U T hT μ' μh').choose,
            (exists_finitePressure_minimizer (d := d) hL U T hT μ' μh').choose_spec.1⟩
      let ρseq : ℕ → ℝ := fun L =>
        if hL : 3 ≤ L then
          letI : NeZero L := neZeroOfThreeLe hL
          elecDensityFinite (getMin L hL).1
        else 0
      let gseq : ℕ → ℝ := fun L =>
        if hL : 3 ≤ L then
          letI : NeZero L := neZeroOfThreeLe hL
          heavyDensityFinite (getMin L hL).1
        else 0
      have hdens_tendsto := lem33_tendsto_of_subgrad_and_hasFDerivAt (sys U T hT) μ' μh' r_e r_h
        hderiv ρseq gseq (fun L hL => by
          have : NeZero L := neZeroOfThreeLe hL
          simp only [ρseq, gseq, hL, ↓reduceDIte]
          exact lem33_minimizer_isSubgrad2 hL U T hT μ' μh' (getMin L hL).1 (getMin L hL).2)
      -- Show |r_e - (1 - r_h) * freeDensity d μ'| ≤ ω lam + C_T * T + ε_mult * ε for all ε > 0
      have hmain : |r_e - (1 - r_h) * freeDensity d μ'| ≤ ω lam + C_T * T := by
        have hcoeff_pos : 0 < 2 + 2 / (lam * c_star) + 4 / U₁ := by positivity
        refine le_of_forall_pos_le_add fun η hη => ?_
        set ε : ℝ := η / (2 + 2 / (lam * c_star) + 4 / U₁)
        have hε : 0 < ε := div_pos hη hcoeff_pos
        have hseq_lim : Filter.Tendsto
            (fun L : ℕ => |ρseq L - (1 - gseq L) * freeDensity d μ'|)
            Filter.atTop (nhds |r_e - (1 - r_h) * freeDensity d μ'|) :=
          (hdens_tendsto.1.sub ((tendsto_const_nhds.sub hdens_tendsto.2).mul_const _)).abs
        have hev_ratio : ∀ᶠ L : ℕ in Filter.atTop,
            C_ap * ((L ^ (d - 1) : ℕ) : ℝ) / ((L ^ d : ℕ) : ℝ) ≤ ε :=
          hratio_zero.eventually (ge_mem_nhds hε)
        have hev_bound : ∀ᶠ L : ℕ in Filter.atTop,
            |ρseq L - (1 - gseq L) * freeDensity d μ'| ≤
              ω lam + C_T * T + ε * (2 + 2 / (lam * c_star) + 4 / U₁) := by
          filter_upwards [Filter.eventually_ge_atTop 3, hfpL ε hε, hriem.1 ε hε,
            hω_bound μ' lam hlam_pos ε hε, hev_ratio] with L hL3 hLfp hLriem hLwin hLrat
          have : NeZero L := neZeroOfThreeLe hL3
          have hρ_eq : ρseq L = elecDensityFinite (getMin L hL3).1 := by simp [ρseq, hL3]
          have hg_eq : gseq L = heavyDensityFinite (getMin L hL3).1 := by simp [gseq, hL3]
          rw [hρ_eq, hg_eq]
          have hapL := hapriori μ' hμ' μh' U hU_ap_ge T hT L hL3 (getMin L hL3).1
          dsimp only at hapL
          cases U with
          | infinite =>
            dsimp only at hapL
            have hW0 : ∑ W : Finset (Torus d L), (getMin L hL3).1.heavyLaw W *
                ∑ x ∈ W, ((getMin L hL3).1.dm W x x).re = 0 := by
              refine Finset.sum_eq_zero fun W _ => ?_
              have hx0 : ∑ x ∈ W, ((getMin L hL3).1.dm W x x).re = 0 :=
                Finset.sum_eq_zero fun x hx => by
                  rw [((getMin L hL3).1.dm_admissible W).2 rfl x hx x]; simp
              rw [hx0, mul_zero]
            exact lem33_finite_density_bound hd hL3 c_star U₁ C_ap hc_star hU₁_pos
              μ' μh' hμ'_abs .infinite hU_16_ge T hT lam ε (ω lam) hlam_pos hε
              (getMin L hL3).1 (getMin L hL3).2 0 le_rfl (by rw [hW0, mul_zero])
              hapL (hLfp hL3 μ' hμ' T hT).1 (hLriem hL3 μ' hμ') (hLwin hL3) hLrat
          | finite u =>
            dsimp only at hapL
            have hu_ge : U₁ ≤ u := hU
            have hW_nn : 0 ≤ ∑ W : Finset (Torus d L), (getMin L hL3).1.heavyLaw W *
                ∑ x ∈ W, ((getMin L hL3).1.dm W x x).re :=
              Finset.sum_nonneg fun W _ => mul_nonneg ((getMin L hL3).1.heavyLaw_nonneg W)
                (Finset.sum_nonneg fun x _ =>
                  (lem33_isOneParticleDM_diag_bounds ((getMin L hL3).1.dm_admissible W).1 x).1)
            exact lem33_finite_density_bound hd hL3 c_star U₁ C_ap hc_star hU₁_pos
              μ' μh' hμ'_abs (.finite u) hU_16_ge T hT lam ε (ω lam) hlam_pos hε
              (getMin L hL3).1 (getMin L hL3).2
              ((u / 2) * ∑ W : Finset (Torus d L), (getMin L hL3).1.heavyLaw W *
                ∑ x ∈ W, ((getMin L hL3).1.dm W x x).re)
              (mul_nonneg (by linarith) hW_nn) (by nlinarith)
              hapL (hLfp hL3 μ' hμ' T hT).1 (hLriem hL3 μ' hμ') (hLwin hL3) hLrat
        have hle := le_of_tendsto hseq_lim hev_bound
        have hε_eq : ε * (2 + 2 / (lam * c_star) + 4 / U₁) = η :=
          div_mul_cancel₀ η (ne_of_gt hcoeff_pos)
        linarith
      linarith [hmain, hω_le, hCT_T]
    -- Lift from differentiability points on K' to arbitrary subgradients at (μ, μh) via Rockafellar 25.6
    intro r_e r_h hsub
    have hP_conv : ConvexOn ℝ Set.univ (fun p : ℝ × ℝ => pressure d U T p.1 p.2) :=
      lem33_pressure_convexOn (sys U T hT)
    have hmem_hull := hConv.rockafellar_25_6 (fun p : ℝ × ℝ => pressure d U T p.1 p.2) hP_conv
      (μ, μh) (r_e, r_h) hsub
    let S_ok : Set (ℝ × ℝ) := {ξ : ℝ × ℝ | |ξ.1 - (1 - ξ.2) * freeDensity d μ| ≤ ν'}
    have hS_conv : Convex ℝ S_ok := by
      intro x hx y hy a b ha hb hab
      change |(a * x.1 + b * y.1) - (1 - (a * x.2 + b * y.2)) * freeDensity d μ| ≤ ν'
      have heq : (a * x.1 + b * y.1) - (1 - (a * x.2 + b * y.2)) * freeDensity d μ =
          a * (x.1 - (1 - x.2) * freeDensity d μ) + b * (y.1 - (1 - y.2) * freeDensity d μ) := by
        calc (a * x.1 + b * y.1) - (1 - (a * x.2 + b * y.2)) * freeDensity d μ
            = (a * x.1 + b * y.1) - ((a + b) - (a * x.2 + b * y.2)) * freeDensity d μ := by
              rw [hab]
          _ = _ := by ring
      rw [heq]
      calc |a * (x.1 - (1 - x.2) * freeDensity d μ) + b * (y.1 - (1 - y.2) * freeDensity d μ)|
          ≤ |a * (x.1 - (1 - x.2) * freeDensity d μ)| +
            |b * (y.1 - (1 - y.2) * freeDensity d μ)| := abs_add_le _ _
        _ = a * |x.1 - (1 - x.2) * freeDensity d μ| +
            b * |y.1 - (1 - y.2) * freeDensity d μ| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * ν' + b * ν' := add_le_add
            (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
        _ = ν' := by rw [← add_mul, hab, one_mul]
    have hS_sub :
        {ξ : ℝ × ℝ | ∃ (u gu : ℕ → ℝ × ℝ),
          Filter.Tendsto u Filter.atTop (nhds (μ, μh)) ∧
          Filter.Tendsto gu Filter.atTop (nhds ξ) ∧
          ∀ n : ℕ, HasFDerivAt (fun p : ℝ × ℝ => pressure d U T p.1 p.2)
            ((gu n).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (gu n).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) (u n)} ⊆ S_ok := by
      rintro ξ ⟨u, gu, hu, hgu, hdu⟩
      change |ξ.1 - (1 - ξ.2) * freeDensity d μ| ≤ ν'
      have hu1 : Filter.Tendsto (fun n => (u n).1) Filter.atTop (nhds μ) :=
        continuous_fst.continuousAt.tendsto.comp hu
      have hgu1 : Filter.Tendsto (fun n => (gu n).1) Filter.atTop (nhds ξ.1) :=
        continuous_fst.continuousAt.tendsto.comp hgu
      have hgu2 : Filter.Tendsto (fun n => (gu n).2) Filter.atTop (nhds ξ.2) :=
        continuous_snd.continuousAt.tendsto.comp hgu
      have hn_u : Filter.Tendsto (fun n => freeDensity d (u n).1) Filter.atTop
          (nhds (freeDensity d μ)) :=
        (hn_cont.tendsto μ).comp hu1
      have hval_tendsto : Filter.Tendsto
          (fun n => |(gu n).1 - (1 - (gu n).2) * freeDensity d (u n).1|)
          Filter.atTop (nhds |ξ.1 - (1 - ξ.2) * freeDensity d μ|) :=
        (hgu1.sub ((tendsto_const_nhds.sub hgu2).mul hn_u)).abs
      have hev_K' : ∀ᶠ n : ℕ in Filter.atTop, (u n).1 ∈ K' := by
        filter_upwards [hu1.eventually (Ioo_mem_nhds (by linarith : μ - δ < μ)
          (by linarith : μ < μ + δ))] with n hn
        exact hK_nbhd μ hμ hn
      have hev_le : ∀ᶠ n : ℕ in Filter.atTop,
          |(gu n).1 - (1 - (gu n).2) * freeDensity d (u n).1| ≤ ν' := by
        filter_upwards [hev_K'] with n hn
        exact hdiff_bound (u n).1 (u n).2 (gu n).1 (gu n).2 hn (hdu n)
      exact le_of_tendsto hval_tendsto hev_le
    exact convexHull_min hS_sub hS_conv hmem_hull

end FalicovKimball
