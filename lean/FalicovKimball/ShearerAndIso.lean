/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import FalicovKimball.Defs.Model

/-!
# Track C0: Classical Shearer Inequality, Disjoint-Box Tiling, Cube Relative Isoperimetry,
and Finite Gibbs Variational Principle

All results in this file are proved purely from Lean's three standard axioms with zero external
inputs.
-/

@[expose] public section

namespace FalicovKimball

open scoped BigOperators
open Filter Topology

/-! ### Private helpers: marginals and entropy -/

private lemma marg_expect {d L : ℕ} [NeZero L] (P : Finset (Torus d L) → ℝ)
    (Y : Finset (Torus d L)) (f : Finset (Torus d L) → ℝ) :
    ∑ A, marginalLaw P Y A * f A = ∑ W, P W * f (W ∩ Y) := by
  unfold marginalLaw
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun W _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private lemma marg_nonneg {d L : ℕ} [NeZero L] (P : Finset (Torus d L) → ℝ)
    (hP0 : ∀ W, 0 ≤ P W) (Y A : Finset (Torus d L)) : 0 ≤ marginalLaw P Y A := by
  unfold marginalLaw
  refine Finset.sum_nonneg fun W _ => ?_
  split_ifs
  · exact hP0 W
  · exact le_rfl

private lemma marg_sum {d L : ℕ} [NeZero L] (P : Finset (Torus d L) → ℝ)
    (hP1 : ∑ W, P W = 1) (Y : Finset (Torus d L)) : ∑ A, marginalLaw P Y A = 1 := by
  have h := marg_expect P Y (fun _ => 1)
  simp only [mul_one] at h
  rw [h, hP1]

private lemma marg_pos {d L : ℕ} [NeZero L] (P : Finset (Torus d L) → ℝ)
    (hP0 : ∀ W, 0 ≤ P W) (Y W : Finset (Torus d L)) (hW : 0 < P W) :
    0 < marginalLaw P Y (W ∩ Y) := by
  refine lt_of_lt_of_le hW ?_
  have h := Finset.single_le_sum (s := (Finset.univ : Finset (Finset (Torus d L))))
    (f := fun U => if U ∩ Y = W ∩ Y then P U else 0)
    (fun U _ => by
      split_ifs
      · exact hP0 U
      · exact le_rfl) (Finset.mem_univ W)
  have e : (if W ∩ Y = W ∩ Y then P W else 0) = P W := if_pos rfl
  exact e.symm.trans_le h

private lemma marg_ent {d L : ℕ} [NeZero L] (P : Finset (Torus d L) → ℝ)
    (Y : Finset (Torus d L)) :
    shannonEnt (marginalLaw P Y) = -∑ W, P W * Real.log (marginalLaw P Y (W ∩ Y)) :=
  congrArg Neg.neg (marg_expect P Y (fun A => Real.log (marginalLaw P Y A)))

private lemma inter_absorb {V : Type*} [DecidableEq V] {Z Y : Finset V} (hZY : Z ⊆ Y)
    (W : Finset V) : W ∩ Y ∩ Z = W ∩ Z := by
  rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hZY]

private lemma marg_tower {d L : ℕ} [NeZero L] (P : Finset (Torus d L) → ℝ)
    (Y Z : Finset (Torus d L)) (hZY : Z ⊆ Y) (D : Finset (Torus d L)) :
    marginalLaw P Z D = ∑ E, if E ∩ Z = D then marginalLaw P Y E else 0 := by
  have h := marg_expect P Y (fun E => if E ∩ Z = D then (1 : ℝ) else 0)
  simp only [inter_absorb hZY, mul_ite, mul_one, mul_zero] at h
  exact h.symm

private lemma marg_supp {d L : ℕ} [NeZero L] (P : Finset (Torus d L) → ℝ)
    (Y A : Finset (Torus d L)) (hA : ¬ A ⊆ Y) : marginalLaw P Y A = 0 := by
  unfold marginalLaw
  refine Finset.sum_eq_zero fun W _ => if_neg fun h : W ∩ Y = A => hA ?_
  rw [← h]
  exact Finset.inter_subset_right

private lemma marg_anti {d L : ℕ} [NeZero L] (P : Finset (Torus d L) → ℝ)
    (hP0 : ∀ W, 0 ≤ P W) {Z Y : Finset (Torus d L)} (hZY : Z ⊆ Y) (W : Finset (Torus d L)) :
    marginalLaw P Y (W ∩ Y) ≤ marginalLaw P Z (W ∩ Z) := by
  unfold marginalLaw
  refine Finset.sum_le_sum fun U _ => ?_
  by_cases h : U ∩ Y = W ∩ Y
  · have h' : U ∩ Z = W ∩ Z := by
      rw [← inter_absorb hZY U, h, inter_absorb hZY W]
    rw [if_pos h, if_pos h']
  · rw [if_neg h]
    split_ifs
    · exact hP0 U
    · exact le_rfl

private lemma marg_univ {d L : ℕ} [NeZero L] (P : Finset (Torus d L) → ℝ) :
    marginalLaw P Finset.univ = P := by
  funext A
  unfold marginalLaw
  simp

private lemma ent_empty {d L : ℕ} [NeZero L] (P : Finset (Torus d L) → ℝ)
    (hP1 : ∑ W, P W = 1) : shannonEnt (marginalLaw P (∅ : Finset (Torus d L))) = 0 := by
  have h : marginalLaw P (∅ : Finset (Torus d L)) ∅ = 1 := by
    unfold marginalLaw
    simp [hP1]
  rw [marg_ent]
  simp [h]

private lemma ent_mono {d L : ℕ} [NeZero L] (P : Finset (Torus d L) → ℝ)
    (hP0 : ∀ W, 0 ≤ P W) {Z Y : Finset (Torus d L)} (hZY : Z ⊆ Y) :
    shannonEnt (marginalLaw P Z) ≤ shannonEnt (marginalLaw P Y) := by
  rw [marg_ent P Z, marg_ent P Y]
  refine neg_le_neg (Finset.sum_le_sum fun W _ => ?_)
  rcases (hP0 W).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (marg_pos P hP0 Y W h) (marg_anti P hP0 hZY W)) h.le

private lemma log_avg_le {ι : Type*} [Fintype ι] (P r : ι → ℝ) (h0 : ∀ W, 0 ≤ P W)
    (h1 : ∑ W, P W = 1) (hr : ∀ W, 0 < P W → 0 < r W) (hs : ∑ W, P W * r W ≤ 1) :
    ∑ W, P W * Real.log (r W) ≤ 0 := by
  have h : ∀ W, P W * Real.log (r W) ≤ P W * r W - P W := by
    intro W
    rcases (h0 W).eq_or_lt with h | h
    · rw [← h]
      simp
    · have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hr W h)) h.le
      rw [mul_sub, mul_one] at h2
      exact h2
  have h3 : ∑ W, P W * Real.log (r W) ≤ ∑ W, (P W * r W - P W) :=
    Finset.sum_le_sum fun W _ => h W
  rw [Finset.sum_sub_distrib, h1] at h3
  linarith

private lemma ent_submod {d L : ℕ} [NeZero L] (P : Finset (Torus d L) → ℝ)
    (hP0 : ∀ W, 0 ≤ P W) (hP1 : ∑ W, P W = 1) (A B : Finset (Torus d L)) :
    shannonEnt (marginalLaw P (A ∪ B)) + shannonEnt (marginalLaw P (A ∩ B)) ≤
      shannonEnt (marginalLaw P A) + shannonEnt (marginalLaw P B) := by
  have hn := marg_nonneg P hP0
  have iUA : ∀ C : Finset (Torus d L), C ∩ (A ∪ B) ∩ A = C ∩ A :=
    fun C => inter_absorb Finset.subset_union_left C
  have iUB : ∀ C : Finset (Torus d L), C ∩ (A ∪ B) ∩ B = C ∩ B :=
    fun C => inter_absorb Finset.subset_union_right C
  have iAI : ∀ C : Finset (Torus d L), C ∩ A ∩ (A ∩ B) = C ∩ (A ∩ B) :=
    fun C => inter_absorb Finset.inter_subset_left C
  have iBI : ∀ C : Finset (Torus d L), C ∩ B ∩ (A ∩ B) = C ∩ (A ∩ B) :=
    fun C => inter_absorb Finset.inter_subset_right C
  have iUI : ∀ C : Finset (Torus d L), C ∩ (A ∪ B) ∩ (A ∩ B) = C ∩ (A ∩ B) :=
    fun C => inter_absorb (Finset.inter_subset_left.trans Finset.subset_union_left) C
  obtain ⟨G, hG⟩ : ∃ G : Finset (Torus d L) × Finset (Torus d L) → ℝ, ∀ E F,
      G (E, F) = if E ∩ (A ∩ B) = F ∩ (A ∩ B) then
        marginalLaw P A E * marginalLaw P B F / marginalLaw P (A ∩ B) (F ∩ (A ∩ B)) else 0 :=
    ⟨fun p => if p.1 ∩ (A ∩ B) = p.2 ∩ (A ∩ B) then
        marginalLaw P A p.1 * marginalLaw P B p.2 /
          marginalLaw P (A ∩ B) (p.2 ∩ (A ∩ B)) else 0, fun _ _ => rfl⟩
  have hG0 : ∀ p, 0 ≤ G p := by
    rintro ⟨E, F⟩
    rw [hG]
    split_ifs
    · exact div_nonneg (mul_nonneg (hn _ _) (hn _ _)) (hn _ _)
    · exact le_rfl
  have step1 : ∀ C : Finset (Torus d L),
      marginalLaw P (A ∪ B) C * (marginalLaw P A (C ∩ A) * marginalLaw P B (C ∩ B) /
        (marginalLaw P (A ∪ B) C * marginalLaw P (A ∩ B) (C ∩ (A ∩ B)))) ≤
      if C ⊆ A ∪ B then G (C ∩ A, C ∩ B) else 0 := by
    intro C
    by_cases hC : C ⊆ A ∪ B
    · rw [if_pos hC, hG, if_pos ((iAI C).trans (iBI C).symm), iBI]
      rcases (hn (A ∪ B) C).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]
        exact div_nonneg (mul_nonneg (hn _ _) (hn _ _)) (hn _ _)
      · exact le_of_eq (by rw [← mul_div_assoc, mul_div_mul_left _ _ h0.ne'])
    · rw [if_neg hC, marg_supp P _ _ hC, zero_mul]
  have hinj : Set.InjOn (fun C : Finset (Torus d L) => (C ∩ A, C ∩ B))
      ((Finset.univ.filter fun C : Finset (Torus d L) => C ⊆ A ∪ B :
        Finset (Finset (Torus d L))) : Set (Finset (Torus d L))) := by
    intro C hC C' hC' h
    have hC1 : C ⊆ A ∪ B := (Finset.mem_filter.mp (Finset.mem_coe.mp hC)).2
    have hC2 : C' ⊆ A ∪ B := (Finset.mem_filter.mp (Finset.mem_coe.mp hC')).2
    have h1 : C ∩ A = C' ∩ A := congrArg Prod.fst h
    have h2 : C ∩ B = C' ∩ B := congrArg Prod.snd h
    calc C = C ∩ A ∪ C ∩ B := by
          rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hC1]
      _ = C' ∩ A ∪ C' ∩ B := by rw [h1, h2]
      _ = C' := by rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hC2]
  have step2 : (∑ C : Finset (Torus d L), if C ⊆ A ∪ B then G (C ∩ A, C ∩ B) else 0) ≤
      ∑ p, G p := by
    rw [← Finset.sum_filter]
    have h := Finset.sum_image (f := G) hinj
    exact h.symm.trans_le (Finset.sum_le_univ_sum_of_nonneg hG0)
  have step3 : ∑ p, G p ≤ 1 := by
    rw [Fintype.sum_prod_type_right, ← marg_sum P hP1 B]
    refine Finset.sum_le_sum fun F _ => ?_
    have h1 : ∑ E, G (E, F) = (∑ E, if E ∩ (A ∩ B) = F ∩ (A ∩ B) then marginalLaw P A E else 0) *
        (marginalLaw P B F / marginalLaw P (A ∩ B) (F ∩ (A ∩ B))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun E _ => ?_
      rw [hG, ite_mul, zero_mul, mul_div_assoc]
    rw [h1, ← marg_tower P A (A ∩ B) Finset.inter_subset_left (F ∩ (A ∩ B))]
    rcases (hn (A ∩ B) (F ∩ (A ∩ B))).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      exact hn _ _
    · exact le_of_eq (by rw [mul_comm, div_mul_cancel₀ _ h0.ne'])
  have hr : ∑ W, P W * (marginalLaw P A (W ∩ A) * marginalLaw P B (W ∩ B) /
      (marginalLaw P (A ∪ B) (W ∩ (A ∪ B)) * marginalLaw P (A ∩ B) (W ∩ (A ∩ B)))) ≤ 1 := by
    have h := marg_expect P (A ∪ B) (fun C => marginalLaw P A (C ∩ A) * marginalLaw P B (C ∩ B) /
      (marginalLaw P (A ∪ B) C * marginalLaw P (A ∩ B) (C ∩ (A ∩ B))))
    simp only [iUA, iUB, iUI] at h
    rw [← h]
    exact (Finset.sum_le_sum fun C _ => step1 C).trans (step2.trans step3)
  have hlog := log_avg_le P (fun W => marginalLaw P A (W ∩ A) * marginalLaw P B (W ∩ B) /
      (marginalLaw P (A ∪ B) (W ∩ (A ∪ B)) * marginalLaw P (A ∩ B) (W ∩ (A ∩ B)))) hP0 hP1
    (fun W h => div_pos (mul_pos (marg_pos P hP0 _ W h) (marg_pos P hP0 _ W h))
      (mul_pos (marg_pos P hP0 _ W h) (marg_pos P hP0 _ W h))) hr
  have hsplit : ∀ W, P W * Real.log (marginalLaw P A (W ∩ A) * marginalLaw P B (W ∩ B) /
      (marginalLaw P (A ∪ B) (W ∩ (A ∪ B)) * marginalLaw P (A ∩ B) (W ∩ (A ∩ B)))) =
      P W * Real.log (marginalLaw P A (W ∩ A)) + P W * Real.log (marginalLaw P B (W ∩ B)) -
        P W * Real.log (marginalLaw P (A ∪ B) (W ∩ (A ∪ B))) -
        P W * Real.log (marginalLaw P (A ∩ B) (W ∩ (A ∩ B))) := by
    intro W
    rcases (hP0 W).eq_or_lt with h | h
    · rw [← h]
      simp
    · have a1 := (marg_pos P hP0 A W h).ne'
      have a2 := (marg_pos P hP0 B W h).ne'
      have a3 := (marg_pos P hP0 (A ∪ B) W h).ne'
      have a4 := (marg_pos P hP0 (A ∩ B) W h).ne'
      rw [Real.log_div (mul_ne_zero a1 a2) (mul_ne_zero a3 a4), Real.log_mul a1 a2,
        Real.log_mul a3 a4]
      ring
  have hlog2 := (Finset.sum_congr rfl fun W (_ : W ∈ Finset.univ) => hsplit W).symm.trans_le hlog
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hlog2
  rw [marg_ent P (A ∪ B), marg_ent P (A ∩ B), marg_ent P A, marg_ent P B]
  linarith

private lemma shearer_abs {V ι : Type*} [DecidableEq V] [Fintype ι] (h : Finset V → ℝ)
    (h0 : h ∅ = 0) (hm : ∀ A B, A ⊆ B → h A ≤ h B)
    (hs : ∀ A B, h (A ∪ B) + h (A ∩ B) ≤ h A + h B) (S : ι → Finset V) (m : ℕ)
    (hc : ∀ x, m ≤ (Finset.univ.filter fun a => x ∈ S a).card) (T : Finset V) :
    (m : ℝ) * h T ≤ ∑ a, h (S a ∩ T) := by
  induction T using Finset.induction_on with
  | empty => simp [h0]
  | insert x T hx ih =>
    have hδ : 0 ≤ h (insert x T) - h T := sub_nonneg.mpr (hm _ _ (Finset.subset_insert x T))
    have key : ∀ a, h (S a ∩ T) + (if x ∈ S a then h (insert x T) - h T else 0) ≤
        h (S a ∩ insert x T) := by
      intro a
      by_cases hxa : x ∈ S a
      · have e0 : S a ∩ insert x T = insert x (S a ∩ T) := by
          ext y
          by_cases hy : y = x
          · subst hy
            simp [hxa]
          · simp [hy]
        have e1 : insert x (S a ∩ T) ∪ T = insert x T := by
          ext y
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_inter]
          tauto
        have e2 : insert x (S a ∩ T) ∩ T = S a ∩ T := by
          ext y
          by_cases hy : y = x
          · subst hy
            simp [hx]
          · simp [hy]
        have h1 := hs (insert x (S a ∩ T)) T
        rw [e1, e2] at h1
        rw [if_pos hxa, e0]
        linarith
      · have e0 : S a ∩ insert x T = S a ∩ T := by
          ext y
          by_cases hy : y = x
          · subst hy
            simp [hxa]
          · simp [hy]
        rw [if_neg hxa, e0, add_zero]
    have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => key a
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum
    have hcR : (m : ℝ) ≤ ((Finset.univ.filter fun a => x ∈ S a).card : ℝ) :=
      Nat.cast_le.mpr (hc x)
    have h2 := mul_le_mul_of_nonneg_right hcR hδ
    rw [mul_sub] at h2
    linarith

private lemma ent_shearer {d L : ℕ} [NeZero L] {ι : Type*} [Fintype ι]
    (P : Finset (Torus d L) → ℝ) (hP0 : ∀ W, 0 ≤ P W) (hP1 : ∑ W, P W = 1)
    (S : ι → Finset (Torus d L)) (m : ℕ)
    (hc : ∀ x, m ≤ (Finset.univ.filter fun a => x ∈ S a).card) :
    (m : ℝ) * shannonEnt P ≤ ∑ a, shannonEnt (marginalLaw P (S a)) := by
  have h := shearer_abs (fun Y => shannonEnt (marginalLaw P Y)) (ent_empty P hP1)
    (fun A B hAB => ent_mono P hP0 hAB) (ent_submod P hP0 hP1) S m hc Finset.univ
  simp only [Finset.inter_univ, marg_univ] at h
  exact h

private lemma ent_translate {d L : ℕ} [NeZero L] (P : Finset (Torus d L) → ℝ)
    (hInv : ∀ (t : Torus d L) (W : Finset (Torus d L)), P (W.image (· + t)) = P W)
    (Q : Finset (Torus d L)) (t : Torus d L) :
    shannonEnt (marginalLaw P (Q.image (· + t))) = shannonEnt (marginalLaw P Q) := by
  have hinj : Function.Injective (fun x : Torus d L => x + t) := add_left_injective t
  have hbij : Function.Bijective (fun A : Finset (Torus d L) => A.image (· + t)) :=
    Finite.injective_iff_bijective.mp (Finset.image_injective hinj)
  have hM : ∀ A : Finset (Torus d L),
      marginalLaw P (Q.image (· + t)) (A.image (· + t)) = marginalLaw P Q A := by
    intro A
    unfold marginalLaw
    have h := hbij.sum_comp
      (fun W => if W ∩ Q.image (· + t) = A.image (· + t) then P W else 0)
    refine h.symm.trans (Finset.sum_congr rfl fun W _ => ?_)
    have e : W.image (· + t) ∩ Q.image (· + t) = (W ∩ Q).image (· + t) :=
      (Finset.image_inter _ _ hinj).symm
    show (if W.image (· + t) ∩ Q.image (· + t) = A.image (· + t) then P (W.image (· + t)) else 0)
      = if W ∩ Q = A then P W else 0
    rw [e, hInv]
    by_cases h' : W ∩ Q = A
    · rw [if_pos h', if_pos (by rw [h'])]
    · rw [if_neg h', if_neg fun h2 => h' (Finset.image_injective hinj h2)]
  have h := hbij.sum_comp (fun A => marginalLaw P (Q.image (· + t)) A *
    Real.log (marginalLaw P (Q.image (· + t)) A))
  refine congrArg Neg.neg (h.symm.trans (Finset.sum_congr rfl fun A _ => ?_))
  show marginalLaw P (Q.image (· + t)) (A.image (· + t)) *
    Real.log (marginalLaw P (Q.image (· + t)) (A.image (· + t))) = _
  rw [hM]

/-- Nonnegativity and cardinality upper bound `0 ≤ S(P) ≤ |Y| log 2` for a law supported on
    subsets of `Y`. -/
theorem shannonEnt_bounds {d L : ℕ} [NeZero L]
    (P : Finset (Torus d L) → ℝ) (hP0 : ∀ W, 0 ≤ P W) (hP1 : ∑ W, P W = 1)
    (Y : Finset (Torus d L)) :
    0 ≤ shannonEnt (marginalLaw P Y) ∧
    shannonEnt (marginalLaw P Y) ≤ (Y.card : ℝ) * Real.log 2 := by
  constructor
  · have h := ent_mono P hP0 (Finset.empty_subset Y)
    rwa [ent_empty P hP1] at h
  · have hK : (0 : ℝ) < (2 : ℝ) ^ Y.card := by positivity
    have h1 : ∀ A, marginalLaw P Y A * (1 / ((2 : ℝ) ^ Y.card * marginalLaw P Y A)) ≤
        if A ⊆ Y then 1 / (2 : ℝ) ^ Y.card else 0 := by
      intro A
      by_cases hA : A ⊆ Y
      · rw [if_pos hA]
        rcases (marg_nonneg P hP0 Y A).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul]
          positivity
        · have h0' := h0.ne'
          refine le_of_eq ?_
          rw [mul_comm ((2 : ℝ) ^ Y.card), ← mul_div_assoc, mul_div_mul_left _ _ h0']
      · rw [if_neg hA, marg_supp P _ _ hA, zero_mul]
    have hf : (Finset.univ.filter fun A : Finset (Torus d L) => A ⊆ Y) = Y.powerset := by
      ext A
      simp
    have h2 : (∑ A : Finset (Torus d L), if A ⊆ Y then 1 / (2 : ℝ) ^ Y.card else 0) = 1 := by
      rw [← Finset.sum_filter, Finset.sum_const, hf, Finset.card_powerset, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      exact mul_one_div_cancel hK.ne'
    have hr : ∑ W, P W * (1 / ((2 : ℝ) ^ Y.card * marginalLaw P Y (W ∩ Y))) ≤ 1 := by
      refine (marg_expect P Y
        (fun A => 1 / ((2 : ℝ) ^ Y.card * marginalLaw P Y A))).symm.trans_le ?_
      exact (Finset.sum_le_sum fun A _ => h1 A).trans h2.le
    have hlog := log_avg_le P (fun W => 1 / ((2 : ℝ) ^ Y.card * marginalLaw P Y (W ∩ Y))) hP0 hP1
      (fun W h => one_div_pos.mpr (mul_pos hK (marg_pos P hP0 Y W h))) hr
    have hsplit : ∀ W, P W * Real.log (1 / ((2 : ℝ) ^ Y.card * marginalLaw P Y (W ∩ Y))) =
        -(P W * Real.log ((2 : ℝ) ^ Y.card)) - P W * Real.log (marginalLaw P Y (W ∩ Y)) := by
      intro W
      rcases (hP0 W).eq_or_lt with h | h
      · rw [← h]
        simp
      · rw [one_div, Real.log_inv, Real.log_mul hK.ne' (marg_pos P hP0 Y W h).ne']
        ring
    have hlog2 := (Finset.sum_congr rfl fun W (_ : W ∈ Finset.univ) => hsplit W).symm.trans_le hlog
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hP1, one_mul,
      Real.log_pow] at hlog2
    rw [marg_ent]
    linarith
/-- Subadditivity of classical Shannon entropy over a finite cover `Λ = ⋃_i Y_i`
    (eq. (3.3), first inequality). -/
theorem shannonEnt_subadd_cover {d L m : ℕ} [NeZero L]
    (P : Finset (Torus d L) → ℝ) (hP0 : ∀ W, 0 ≤ P W) (hP1 : ∑ W, P W = 1)
    (Y : Fin m → Finset (Torus d L)) (hcov : ∀ x : Torus d L, ∃ i : Fin m, x ∈ Y i) :
    shannonEnt P ≤ ∑ i : Fin m, shannonEnt (marginalLaw P (Y i)) := by
  have h := ent_shearer P hP0 hP1 Y 1 (fun x => by
    obtain ⟨i, hi⟩ := hcov x
    exact Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
  rwa [Nat.cast_one, one_mul] at h

/-- **Shearer's inequality for torus translates**
    (eq. (3.3), second inequality, Chung-Graham-Frankl-Shearer 1986):
    for every `Y ⊆ Λ`, `E_t S(P_{Y+t}) ≥ (|Y| / N) S(P)`. -/
theorem shannonEnt_shearer_translates {d L : ℕ} [NeZero L]
    (P : Finset (Torus d L) → ℝ) (hP0 : ∀ W, 0 ≤ P W) (hP1 : ∑ W, P W = 1)
    (Y : Finset (Torus d L)) :
    ((Y.card : ℝ) / ((L ^ d : ℕ) : ℝ)) * shannonEnt P ≤
      (∑ t : Torus d L, shannonEnt (marginalLaw P (Y.image (· + t)))) / ((L ^ d : ℕ) : ℝ) := by
  have h := ent_shearer P hP0 hP1 (fun t : Torus d L => Y.image (· + t)) Y.card (fun x => by
    refine Finset.card_le_card_of_injOn (fun y => x - y) (fun y hy => ?_)
      (fun a _ b _ hab => sub_right_injective hab)
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_image.mpr ⟨y, Finset.mem_coe.mp hy, ?_⟩⟩)
    show y + (x - y) = x
    abel)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

/-- **Disjoint-box tiling entropy lower bound** (local discharge of translated-box entropy for
    translation-invariant torus laws): if `B ∣ L` and `P` is translation-invariant, then the
    entropy per site in a box of side `B` is at least `S(P) / L^d`. -/
theorem shannonEnt_disjoint_tiling_box {d L B : ℕ} [NeZero L] (hB : 1 ≤ B) (hdiv : B ∣ L)
    (P : Finset (Torus d L) → ℝ) (hP0 : ∀ W, 0 ≤ P W) (hP1 : ∑ W, P W = 1)
    (hInv : ∀ (t : Torus d L) (W : Finset (Torus d L)), P (W.image (· + t)) = P W) :
    let Q : Finset (Torus d L) := Finset.univ.filter fun x => ∀ j : Fin d, (x j).val < B
    shannonEnt P / ((L ^ d : ℕ) : ℝ) ≤ shannonEnt (marginalLaw P Q) / ((B ^ d : ℕ) : ℝ) := by
  intro Q
  obtain ⟨k, hk⟩ := hdiv
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hcov : ∀ x : Torus d L, 1 ≤ (Finset.univ.filter fun c : Fin d → Fin k =>
      x ∈ Q.image (· + (fun j => ((B * (c j).val : ℕ) : ZMod L) : Torus d L))).card := by
    intro x
    have hv : ∀ j, (x j).val / B < k := fun j => by
      rw [Nat.div_lt_iff_lt_mul hB]
      calc (x j).val < L := ZMod.val_lt _
        _ = k * B := hk.trans (Nat.mul_comm _ _)
    refine Finset.one_le_card.mpr ⟨fun j => ⟨(x j).val / B, hv j⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr
      ⟨fun j => (((x j).val % B : ℕ) : ZMod L), ?_, ?_⟩⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
      show (((x j).val % B : ℕ) : ZMod L).val < B
      rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.mod_le _ _) (ZMod.val_lt _))]
      exact Nat.mod_lt _ hB
    · funext j
      show (((x j).val % B : ℕ) : ZMod L) + ((B * ((x j).val / B) : ℕ) : ZMod L) = x j
      rw [← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]
  have h := ent_shearer P hP0 hP1 (fun c : Fin d → Fin k =>
      Q.image (· + (fun j => ((B * (c j).val : ℕ) : ZMod L) : Torus d L))) 1 hcov
  have hc : (Finset.univ : Finset (Fin d → Fin k)).card = k ^ d := by simp
  have hsum : (∑ c : Fin d → Fin k, shannonEnt (marginalLaw P
      (Q.image (· + (fun j => ((B * (c j).val : ℕ) : ZMod L) : Torus d L))))) =
      ((k ^ d : ℕ) : ℝ) * shannonEnt (marginalLaw P Q) := by
    refine (Finset.sum_congr rfl fun c _ => ent_translate P hInv Q _).trans ?_
    rw [Finset.sum_const, hc, nsmul_eq_mul]
  rw [Nat.cast_one, one_mul] at h
  have h' := h.trans_eq hsum
  have hB0 : (0 : ℝ) < ((B ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos hB)
  have hLp : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos hL0)
  have hLd : ((L ^ d : ℕ) : ℝ) = ((B ^ d : ℕ) : ℝ) * ((k ^ d : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, ← Nat.mul_pow, ← hk]
  rw [div_le_div_iff₀ hLp hB0]
  calc shannonEnt P * ((B ^ d : ℕ) : ℝ)
      ≤ ((k ^ d : ℕ) : ℝ) * shannonEnt (marginalLaw P Q) * ((B ^ d : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right h' hB0.le
    _ = shannonEnt (marginalLaw P Q) * (((B ^ d : ℕ) : ℝ) * ((k ^ d : ℕ) : ℝ)) := by ring
    _ = shannonEnt (marginalLaw P Q) * ((L ^ d : ℕ) : ℝ) := by rw [hLd]

/-- **Finite Gibbs variational inequality**: for any probability weights `p` on a finite set `s`,
    energies `E`, and temperature `T > 0`,
    `∑_{i ∈ s} p_i (E_i + T log p_i) ≥ -T log ∑_{i ∈ s} exp(-E_i / T)`. -/
theorem gibbs_variational_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty)
    (p E : ι → ℝ) (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) (T : ℝ) (hT : 0 < T) :
    -T * Real.log (∑ i ∈ s, Real.exp (-E i / T)) ≤
      ∑ i ∈ s, p i * (E i + T * Real.log (p i)) := by
  have hZ : 0 < ∑ i ∈ s, Real.exp (-E i / T) := Finset.sum_pos (fun i _ => Real.exp_pos _) hs
  obtain ⟨Z, hZdef⟩ : ∃ Z, Z = ∑ i ∈ s, Real.exp (-E i / T) := ⟨_, rfl⟩
  rw [← hZdef] at hZ ⊢
  have key : ∀ i ∈ s, T * (p i - Real.exp (-E i / T) / Z) ≤
      p i * (E i + T * Real.log (p i)) + p i * (T * Real.log Z) := by
    intro i hi
    have hq : 0 < Real.exp (-E i / T) / Z := div_pos (Real.exp_pos _) hZ
    rcases (hp0 i hi).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul, add_zero, zero_sub]
      have h2 := mul_pos hT hq
      linarith
    · have h1 := Real.log_le_sub_one_of_pos (div_pos hq h)
      rw [Real.log_div hq.ne' h.ne', Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hT h).le
      have e1 : T * p i * (-E i / T - Real.log Z - Real.log (p i)) =
          -(p i * (E i + T * Real.log (p i)) + p i * (T * Real.log Z)) := by
        have e0 : T * (-E i / T) = -E i := by rw [mul_comm, div_mul_cancel₀ _ hT.ne']
        calc T * p i * (-E i / T - Real.log Z - Real.log (p i))
            = p i * (T * (-E i / T)) - T * p i * Real.log Z - T * p i * Real.log (p i) := by ring
          _ = -(p i * (E i + T * Real.log (p i)) + p i * (T * Real.log Z)) := by rw [e0]; ring
      have e2 : T * p i * (Real.exp (-E i / T) / Z / p i - 1) =
          -(T * (p i - Real.exp (-E i / T) / Z)) := by
        have e3 : p i * (Real.exp (-E i / T) / Z / p i) = Real.exp (-E i / T) / Z := by
          rw [mul_comm, div_mul_cancel₀ _ h.ne']
        rw [mul_sub, mul_one, mul_assoc, e3]
        ring
      rw [e1, e2] at h2
      linarith
  have h := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp1, ← Finset.mul_sum, Finset.sum_sub_distrib,
    hp1, ← Finset.sum_div, ← hZdef, div_self hZ.ne'] at h
  linarith

/-- Nearest-neighbor adjacency inside the discrete cube `{0, ..., m - 1}^d`. -/
def cubeAdj {d m : ℕ} (x y : Fin d → Fin m) : Prop :=
  ∃ j : Fin d, (∀ i : Fin d, i ≠ j → x i = y i) ∧
    ((x j).val + 1 = (y j).val ∨ (y j).val + 1 = (x j).val)

instance instDecidableCubeAdj {d m : ℕ} (x y : Fin d → Fin m) : Decidable (cubeAdj x y) :=
  inferInstanceAs (Decidable (∃ j : Fin d, (∀ i : Fin d, i ≠ j → x i = y i) ∧
    ((x j).val + 1 = (y j).val ∨ (y j).val + 1 = (x j).val)))

/-! ### Private helpers: isoperimetry -/

/-- The boundary pairs of `A`. -/
private def isoPr {d m : ℕ} (A : Finset (Fin d → Fin m)) :
    Finset ((Fin d → Fin m) × (Fin d → Fin m)) :=
  (Finset.univ.product Finset.univ).filter fun p : (Fin d → Fin m) × (Fin d → Fin m) =>
    p.1 ∈ A ∧ p.2 ∉ A ∧ cubeAdj p.1 p.2

/-- The slice of `A` at first coordinate `t`. -/
private def isoSl {n m : ℕ} (A : Finset (Fin (n + 1) → Fin m)) (t : Fin m) :
    Finset (Fin n → Fin m) :=
  Finset.univ.filter fun y : Fin n → Fin m => (Fin.cons t y : Fin (n + 1) → Fin m) ∈ A

private lemma mem_isoPr {d m : ℕ} (A : Finset (Fin d → Fin m))
    (p : (Fin d → Fin m) × (Fin d → Fin m)) :
    p ∈ isoPr A ↔ p.1 ∈ A ∧ p.2 ∉ A ∧ cubeAdj p.1 p.2 := by
  unfold isoPr
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h =>
    ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h⟩⟩

private lemma mem_isoSl {n m : ℕ} (A : Finset (Fin (n + 1) → Fin m)) (t : Fin m)
    (y : Fin n → Fin m) : y ∈ isoSl A t ↔ (Fin.cons t y : Fin (n + 1) → Fin m) ∈ A := by
  unfold isoSl
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

private lemma iso_crossing {m : ℕ} (p : Fin m → Prop) (t s : Fin m) (ht : p t) (hs : ¬ p s) :
    ∃ u v : Fin m, p u ∧ ¬ p v ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val) := by
  by_contra hcon
  have step : ∀ u v : Fin m, p u → (u.val + 1 = v.val ∨ v.val + 1 = u.val) → p v := by
    intro u v hu huv
    by_contra hv
    exact hcon ⟨u, v, hu, hv, huv⟩
  have up : ∀ (k : ℕ) (v : Fin m), v.val = t.val + k → p v := by
    intro k
    induction k with
    | zero =>
      intro v hv
      have e : v = t := Fin.ext (by omega)
      rw [e]
      exact ht
    | succ k ih =>
      intro v hv
      have hlt := v.isLt
      exact step ⟨t.val + k, by omega⟩ v (ih _ rfl)
        (Or.inl (by show t.val + k + 1 = v.val; omega))
  have down : ∀ (k : ℕ) (v : Fin m), v.val + k = t.val → p v := by
    intro k
    induction k with
    | zero =>
      intro v hv
      have e : v = t := Fin.ext (by omega)
      rw [e]
      exact ht
    | succ k ih =>
      intro v hv
      have hlt := t.isLt
      exact step ⟨v.val + 1, by omega⟩ v (ih _ (by show v.val + 1 + k = t.val; omega))
        (Or.inr rfl)
  rcases Nat.le_total t.val s.val with h | h
  · exact hs (up (s.val - t.val) s (by omega))
  · exact hs (down (t.val - s.val) s (by omega))

private lemma cubeAdj_symm {d m : ℕ} {x y : Fin d → Fin m} (h : cubeAdj x y) : cubeAdj y x := by
  obtain ⟨j, h1, h2⟩ := h
  exact ⟨j, fun i hi => (h1 i hi).symm, h2.symm⟩

private lemma iso_compl_le {d m : ℕ} (A : Finset (Fin d → Fin m)) :
    (isoPr Aᶜ).card ≤ (isoPr A).card := by
  refine Finset.card_le_card_of_injOn Prod.swap (fun p hp => ?_)
    (fun a _ b _ hab => Prod.swap_injective hab)
  have h := (mem_isoPr _ _).mp (Finset.mem_coe.mp hp)
  refine Finset.mem_coe.mpr ((mem_isoPr _ _).mpr ⟨?_, ?_, cubeAdj_symm h.2.2⟩)
  · have h2 := h.2.1
    rw [Finset.mem_compl, not_not] at h2
    exact h2
  · exact Finset.mem_compl.mp h.1

private lemma iso_sum {n m : ℕ} (A : Finset (Fin (n + 1) → Fin m)) :
    ∑ t, (isoSl A t).card = A.card := by
  have h1 : A.card = ∑ z : Fin (n + 1) → Fin m, if z ∈ A then 1 else 0 := by simp
  have h2 : ∀ t, (isoSl A t).card =
      ∑ y : Fin n → Fin m, if (Fin.cons t y : Fin (n + 1) → Fin m) ∈ A then 1 else 0 := by
    intro t
    unfold isoSl
    exact Finset.card_filter _ _
  have h3 := (Fin.consEquiv (fun _ : Fin (n + 1) => Fin m)).sum_comp
    (fun z : Fin (n + 1) → Fin m => if z ∈ A then 1 else 0)
  have h4 : (∑ z : Fin (n + 1) → Fin m, if z ∈ A then 1 else 0) =
      ∑ t : Fin m, ∑ y : Fin n → Fin m,
        if (Fin.cons t y : Fin (n + 1) → Fin m) ∈ A then 1 else 0 :=
    h3.symm.trans (Fintype.sum_prod_type _)
  rw [h1]
  exact (Finset.sum_congr rfl fun t _ => h2 t).trans h4.symm

private lemma iso_horiz {n m : ℕ} (A : Finset (Fin (n + 1) → Fin m)) :
    ∑ t, (isoPr (isoSl A t)).card ≤ (isoPr A).card := by
  have hc := Finset.card_sigma (Finset.univ : Finset (Fin m)) (fun t => isoPr (isoSl A t))
  rw [← hc]
  refine Finset.card_le_card_of_injOn
    (fun q : (_ : Fin m) × ((Fin n → Fin m) × (Fin n → Fin m)) =>
      ((Fin.cons q.1 q.2.1 : Fin (n + 1) → Fin m), (Fin.cons q.1 q.2.2 : Fin (n + 1) → Fin m)))
    (fun q hq => ?_) ?_
  · obtain ⟨h1, h2, j, h3, h4⟩ :=
      (mem_isoPr _ _).mp (Finset.mem_sigma.mp (Finset.mem_coe.mp hq)).2
    refine Finset.mem_coe.mpr ((mem_isoPr _ _).mpr
      ⟨(mem_isoSl _ _ _).mp h1, fun h => h2 ((mem_isoSl _ _ _).mpr h), j.succ, ?_, ?_⟩)
    · intro i hi
      by_cases h0 : i = 0
      · subst h0
        rfl
      · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr h0
        have hk : k ≠ j := fun e => hi (by rw [e])
        simpa using h3 k hk
    · simpa using h4
  · rintro ⟨t, y, y'⟩ _ ⟨s, z, z'⟩ _ h
    have h1 : (Fin.cons t y : Fin (n + 1) → Fin m) = Fin.cons s z := congrArg Prod.fst h
    have h2 : (Fin.cons t y' : Fin (n + 1) → Fin m) = Fin.cons s z' := congrArg Prod.snd h
    have e0 : t = s := by simpa using congrFun h1 0
    have e1 : y = z := by
      funext i
      simpa using congrFun h1 i.succ
    have e2 : y' = z' := by
      funext i
      simpa using congrFun h2 i.succ
    subst e0 e1 e2
    rfl

private lemma iso_vert {n m : ℕ} (A : Finset (Fin (n + 1) → Fin m)) (t s : Fin m) :
    (isoSl A t).card ≤ (isoSl A s).card + (isoPr A).card := by
  have hex : ∀ y : Fin n → Fin m, ∃ q : (Fin (n + 1) → Fin m) × (Fin (n + 1) → Fin m),
      y ∈ isoSl A t \ isoSl A s → q ∈ isoPr A ∧ ∀ i : Fin n, q.1 i.succ = y i := by
    intro y
    by_cases hy : y ∈ isoSl A t \ isoSl A s
    · obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨u, v, hu, hv, huv⟩ := iso_crossing
        (fun u => (Fin.cons u y : Fin (n + 1) → Fin m) ∈ A) t s
        ((mem_isoSl _ _ _).mp hy1) (fun h => hy2 ((mem_isoSl _ _ _).mpr h))
      refine ⟨((Fin.cons u y : Fin (n + 1) → Fin m), (Fin.cons v y : Fin (n + 1) → Fin m)),
        fun _ => ⟨(mem_isoPr _ _).mpr ⟨hu, hv, 0, ?_, ?_⟩, fun i => ?_⟩⟩
      · intro i hi
        obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi
        simp
      · simpa using huv
      · simp
    · exact ⟨((Fin.cons t y : Fin (n + 1) → Fin m), (Fin.cons t y : Fin (n + 1) → Fin m)),
        fun h => absurd h hy⟩
  choose f hf using hex
  have h1 : (isoSl A t \ isoSl A s).card ≤ (isoPr A).card := by
    refine Finset.card_le_card_of_injOn f
      (fun y hy => Finset.mem_coe.mpr (hf y (Finset.mem_coe.mp hy)).1) ?_
    intro y hy y' hy' h
    funext i
    rw [← (hf y (Finset.mem_coe.mp hy)).2 i, h, (hf y' (Finset.mem_coe.mp hy')).2 i]
  have h2 := Finset.card_le_card_sdiff_add_card (s := isoSl A t) (t := isoSl A s)
  omega

private lemma root_facts (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    ∃ r : ℝ, 0 ≤ r ∧ r ^ (k + 1) = x ∧ x ^ ((k : ℝ) / ((k : ℝ) + 1)) = r ^ k := by
  refine ⟨x ^ ((1 : ℝ) / ((k : ℝ) + 1)), Real.rpow_nonneg hx _, ?_, ?_⟩
  · have hk : (1 : ℝ) / ((k : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) = 1 := by
      have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
      rw [Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ hk0]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, hk, Real.rpow_one]
  · have hk : (k : ℝ) / ((k : ℝ) + 1) = (1 : ℝ) / ((k : ℝ) + 1) * (k : ℝ) := by ring
    rw [hk, Real.rpow_mul hx, Real.rpow_natCast]

private lemma min_aux (a N : ℕ) (h : 4 * a < 3 * N) (ha : 0 < a) :
    0 < min a (N - a) ∧ a ≤ 3 * min a (N - a) ∧ min a (N - a) ≤ a := by
  omega

/-- Isoperimetry in dimension `n + 1` for sets of at most half the volume. -/
private def isoH (n : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ A : Finset (Fin (n + 1) → Fin m), 0 < A.card →
    2 * A.card ≤ m ^ (n + 1) →
      c * (A.card : ℝ) ^ ((n : ℝ) / ((n : ℝ) + 1)) ≤ ((isoPr A).card : ℝ)

/-- Isoperimetry in dimension `n + 1` for all nontrivial sets. -/
private def isoS (n : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ A : Finset (Fin (n + 1) → Fin m),
    0 < min A.card (m ^ (n + 1) - A.card) →
      c * ((min A.card (m ^ (n + 1) - A.card) : ℕ) : ℝ) ^ ((n : ℝ) / ((n : ℝ) + 1)) ≤
        ((isoPr A).card : ℝ)

private lemma isoS_of_isoH (n : ℕ) (h : isoH n) : isoS n := by
  unfold isoH at h
  unfold isoS
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun m hm A hA => ?_⟩
  have hcc : Aᶜ.card = m ^ (n + 1) - A.card := by
    rw [Finset.card_compl]
    simp
  by_cases h2 : 2 * A.card ≤ m ^ (n + 1)
  · have e : min A.card (m ^ (n + 1) - A.card) = A.card := Nat.min_eq_left (by omega)
    rw [e] at hA ⊢
    exact h m hm A hA h2
  · have e : min A.card (m ^ (n + 1) - A.card) = Aᶜ.card := by
      rw [hcc]
      exact Nat.min_eq_right (by omega)
    rw [e] at hA ⊢
    refine (h m hm Aᶜ hA (by omega)).trans ?_
    exact Nat.cast_le.mpr (iso_compl_le A)

private lemma isoH_zero : isoH 0 := by
  unfold isoH
  refine ⟨1, one_pos, fun m hm A hA h2 => ?_⟩
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hA
  have hz : ∃ z, z ∉ A := by
    by_contra hcon
    have hall : A = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun z => by
        by_contra hz
        exact hcon ⟨z, hz⟩
    have hcard : A.card = m ^ (0 + 1) := by
      rw [hall]
      simp
    omega
  obtain ⟨z, hz⟩ := hz
  have hconst : ∀ w : Fin (0 + 1) → Fin m, (fun _ => w 0) = w := by
    intro w
    funext i
    rw [Fin.eq_zero i]
  obtain ⟨u, v, hu, hv, huv⟩ := iso_crossing
    (fun u => (fun _ : Fin (0 + 1) => u) ∈ A) (y 0) (z 0)
    (by show (fun _ => y 0) ∈ A; rw [hconst y]; exact hy)
    (by show ¬ (fun _ => z 0) ∈ A; rw [hconst z]; exact hz)
  have hpos : 1 ≤ (isoPr A).card :=
    Finset.card_pos.mpr ⟨((fun _ => u), (fun _ => v)), (mem_isoPr _ _).mpr
      ⟨hu, hv, 0, fun i hi => absurd (Fin.eq_zero i) hi, huv⟩⟩
  have hposR : (1 : ℝ) ≤ ((isoPr A).card : ℝ) := by exact_mod_cast hpos
  simpa using hposR

private lemma isoH_succ (n : ℕ) (hS : isoS n) : isoH (n + 1) := by
  unfold isoS at hS
  unfold isoH
  obtain ⟨c, hc, hS⟩ := hS
  refine ⟨min (1 / 4) (c / 6), lt_min (by norm_num) (by positivity), ?_⟩
  intro m hm A hA h2
  obtain ⟨ρ, hρ0, hρa, hρX⟩ := root_facts (A.card : ℝ) (Nat.cast_nonneg _) (n + 1)
  rw [hρX]
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hapos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA
  have h2' : 2 * (A.card : ℝ) ≤ (m : ℝ) ^ (n + 1 + 1) := by exact_mod_cast h2
  have hρm : ρ ≤ m := by
    by_contra hlt
    have h4 : (m : ℝ) ^ (n + 1 + 1) < ρ ^ (n + 1 + 1) :=
      pow_lt_pow_left₀ (not_le.mp hlt) hm0.le (Nat.succ_ne_zero (n + 1))
    rw [hρa] at h4
    have h5 : (A.card : ℝ) ≤ 2 * (A.card : ℝ) := le_mul_of_one_le_left hapos.le one_le_two
    exact lt_irrefl _ ((h5.trans h2').trans_lt h4)
  have hρpos : 0 < ρ := by
    rcases hρ0.eq_or_lt with h | h
    · exfalso
      rw [← h, zero_pow (Nat.succ_ne_zero (n + 1))] at hρa
      linarith
    · exact h
  have hsumR : ∑ t, ((isoSl A t).card : ℝ) = (A.card : ℝ) := by exact_mod_cast iso_sum A
  obtain ⟨s, hs⟩ : ∃ s, (m : ℝ) * ((isoSl A s).card : ℝ) ≤ (A.card : ℝ) := by
    by_contra hcon
    have h := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin m)))
      (f := fun _ => (A.card : ℝ)) (g := fun s => (m : ℝ) * ((isoSl A s).card : ℝ))
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun s _ => not_le.mp fun h => hcon ⟨s, h⟩)
    rw [← Finset.mul_sum, hsumR, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    exact lt_irrefl _ h
  have hX0 : 0 ≤ ρ ^ (n + 1) := pow_nonneg hρ0 _
  have hXN : ρ ^ (n + 1) ≤ (m : ℝ) ^ (n + 1) := pow_le_pow_left₀ hρ0 hρm _
  have haX : (A.card : ℝ) = ρ ^ (n + 1) * ρ := hρa.symm.trans (pow_succ ρ (n + 1))
  have hsX : ((isoSl A s).card : ℝ) ≤ ρ ^ (n + 1) := by
    refine le_of_mul_le_mul_left ?_ hm0
    have h3 := mul_le_mul_of_nonneg_left hρm hX0
    linarith [mul_comm (m : ℝ) (ρ ^ (n + 1))]
  have hsN : 2 * ((isoSl A s).card : ℝ) ≤ (m : ℝ) ^ (n + 1) := by
    refine le_of_mul_le_mul_left ?_ hm0
    have h3 : (m : ℝ) ^ (n + 1 + 1) = m * (m : ℝ) ^ (n + 1) := pow_succ' _ _
    rw [h3] at h2'
    linarith
  have hV : ∀ t, ((isoSl A t).card : ℝ) ≤ ((isoSl A s).card : ℝ) + ((isoPr A).card : ℝ) := by
    intro t
    exact_mod_cast iso_vert A t s
  have hmin4 := mul_le_mul_of_nonneg_right (min_le_left (1 / 4 : ℝ) (c / 6)) hX0
  have hmin6 := mul_le_mul_of_nonneg_right (min_le_right (1 / 4 : ℝ) (c / 6)) hX0
  by_cases h1 : ∃ t, 3 * (m : ℝ) ^ (n + 1) ≤ 4 * ((isoSl A t).card : ℝ)
  · obtain ⟨t, ht⟩ := h1
    have h3 := hV t
    linarith
  by_cases h3 : ∃ t, 2 * ρ ^ (n + 1) ≤ ((isoSl A t).card : ℝ)
  · obtain ⟨t, ht⟩ := h3
    have h4 := hV t
    linarith
  have hslice : ∀ t, c / 6 * ((isoSl A t).card : ℝ) ≤ ρ * ((isoPr (isoSl A t)).card : ℝ) := by
    intro t
    rcases Nat.eq_zero_or_pos (isoSl A t).card with h0 | hpos
    · rw [h0, Nat.cast_zero, mul_zero]
      positivity
    have hltR : 4 * ((isoSl A t).card : ℝ) < 3 * (m : ℝ) ^ (n + 1) :=
      not_le.mp fun h => h1 ⟨t, h⟩
    have hlt : 4 * (isoSl A t).card < 3 * m ^ (n + 1) := by exact_mod_cast hltR
    have hltX : ((isoSl A t).card : ℝ) < 2 * ρ ^ (n + 1) := not_le.mp fun h => h3 ⟨t, h⟩
    obtain ⟨p1, p2, p3⟩ := min_aux _ _ hlt hpos
    have hb := hS m hm (isoSl A t) p1
    obtain ⟨μ, hμ⟩ : ∃ μ, μ = min (isoSl A t).card (m ^ (n + 1) - (isoSl A t).card) := ⟨_, rfl⟩
    rw [← hμ] at hb p2 p3
    obtain ⟨r, hr0, hrμ, hrX⟩ := root_facts (μ : ℝ) (Nat.cast_nonneg _) n
    rw [hrX] at hb
    have p2' : ((isoSl A t).card : ℝ) ≤ 3 * (μ : ℝ) := by exact_mod_cast p2
    have p3' : (μ : ℝ) ≤ ((isoSl A t).card : ℝ) := by exact_mod_cast p3
    have hr2 : r ≤ 2 * ρ := by
      by_contra hlt2
      have h4 : (2 * ρ) ^ (n + 1) < r ^ (n + 1) :=
        pow_lt_pow_left₀ (not_le.mp hlt2) (by positivity) (Nat.succ_ne_zero n)
      rw [mul_pow, hrμ] at h4
      have h5 : (2 : ℝ) ≤ 2 ^ (n + 1) := by
        have h6 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
        rw [pow_succ]
        linarith
      have h7 := mul_le_mul_of_nonneg_right h5 hX0
      linarith
    have e : (μ : ℝ) = r ^ n * r := hrμ.symm.trans (pow_succ r n)
    calc c / 6 * ((isoSl A t).card : ℝ) ≤ c / 6 * (3 * (μ : ℝ)) :=
          mul_le_mul_of_nonneg_left p2' (by positivity)
      _ = c / 2 * r ^ n * r := by rw [e]; ring
      _ ≤ c / 2 * r ^ n * (2 * ρ) := mul_le_mul_of_nonneg_left hr2 (by positivity)
      _ = ρ * (c * r ^ n) := by ring
      _ ≤ ρ * ((isoPr (isoSl A t)).card : ℝ) := mul_le_mul_of_nonneg_left hb hρ0
  have hH : ∑ t, ((isoPr (isoSl A t)).card : ℝ) ≤ ((isoPr A).card : ℝ) := by
    exact_mod_cast iso_horiz A
  have hfin : c / 6 * (A.card : ℝ) ≤ ρ * ((isoPr A).card : ℝ) := by
    calc c / 6 * (A.card : ℝ) = ∑ t, c / 6 * ((isoSl A t).card : ℝ) := by
          rw [← Finset.mul_sum, hsumR]
      _ ≤ ∑ t, ρ * ((isoPr (isoSl A t)).card : ℝ) := Finset.sum_le_sum fun t _ => hslice t
      _ = ρ * ∑ t, ((isoPr (isoSl A t)).card : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ ρ * ((isoPr A).card : ℝ) := mul_le_mul_of_nonneg_left hH hρ0
  rw [haX] at hfin
  refine hmin6.trans (le_of_mul_le_mul_left ?_ hρpos)
  calc ρ * (c / 6 * ρ ^ (n + 1)) = c / 6 * (ρ ^ (n + 1) * ρ) := by ring
    _ ≤ ρ * ((isoPr A).card : ℝ) := hfin

private lemma isoH_all (n : ℕ) : isoH n := by
  induction n with
  | zero => exact isoH_zero
  | succ n ih => exact isoH_succ n (isoS_of_isoH n ih)

/-- The isoperimetric inequality in every dimension `n + 2`. -/
private lemma iso_two_le (n : ℕ) :
    ∃ c_iso : ℝ, 0 < c_iso ∧
      ∀ (m : ℕ), 1 ≤ m →
        ∀ A : Finset (Fin (n + 1 + 1) → Fin m),
          c_iso * ((min A.card (m ^ (n + 1 + 1) - A.card) : ℕ) : ℝ) ^
              ((((n + 1 + 1 : ℕ) : ℝ) - 1) / ((n + 1 + 1 : ℕ) : ℝ)) ≤ ((isoPr A).card : ℝ) := by
  have h := isoS_of_isoH (n + 1) (isoH_all (n + 1))
  unfold isoS at h
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun m hm A => ?_⟩
  have e : (((n + 1 + 1 : ℕ) : ℝ) - 1) / ((n + 1 + 1 : ℕ) : ℝ) =
      ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) := by
    rw [Nat.cast_add (n + 1) 1, Nat.cast_one, add_sub_cancel_right]
  rw [e]
  rcases Nat.eq_zero_or_pos (min A.card (m ^ (n + 1 + 1) - A.card)) with h0 | hpos
  · have hne : ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    rw [h0, Nat.cast_zero, Real.zero_rpow hne, mul_zero]
    exact Nat.cast_nonneg _
  · exact h m hm A hpos

/-- **Discrete relative isoperimetric inequality inside a cube `{0, ..., m - 1}^d`**:
    for every `d ≥ 2`, there exists `c_iso > 0` depending only on `d` such that for every
    `m ≥ 1` and every `A ⊆ {0, ..., m - 1}^d`, the number of nearest-neighbor boundary pairs
    `(x, y)` with `x ∈ A`, `y ∉ A` is at least `c_iso * min(|A|, m^d - |A|)^{(d-1)/d}`. -/
theorem discrete_cube_rel_isoperimetry (d : ℕ) (hd : 2 ≤ d) :
    ∃ c_iso : ℝ, 0 < c_iso ∧
      ∀ (m : ℕ), 1 ≤ m →
        ∀ A : Finset (Fin d → Fin m),
          c_iso * ((min A.card (m ^ d - A.card) : ℕ) : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
            (((Finset.univ.product Finset.univ).filter fun p : (Fin d → Fin m) × (Fin d → Fin m) =>
              p.1 ∈ A ∧ p.2 ∉ A ∧ cubeAdj p.1 p.2).card : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 + 1 := ⟨d - 2, by omega⟩
  exact iso_two_le n

end FalicovKimball
