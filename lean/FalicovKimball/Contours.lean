/-
Copyright (C) the author 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: the author
-/
module

public import FalicovKimball.Defs.Multiscale
public import FalicovKimball.ShearerAndIso

/-!
# Track C: Multiscale Reading Algorithm, Contour Payment (Lemma 5.1), and Leaf Counting (Proposition 7.1)

Proves Lemma 5.1 (parts (a), (b), and (c)) and Proposition 7.1 purely from Lean's three standard
axioms using discrete cube relative isoperimetry from `ShearerAndIso.lean`.
-/

@[expose] public section

namespace FalicovKimball

open scoped BigOperators
open Filter Topology

/-! ### Private Helpers: Arithmetic, `ZMod`, `levelSide`, `cubeSites`, and Reading Invariants -/

private lemma zmod_val_lt {n : ℕ} [NeZero n] (a : ZMod n) : a.val < n := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => exact a.isLt

private lemma zmod_val_inj {n : ℕ} [NeZero n] {a b : ZMod n} (h : a.val = b.val) : a = b := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => exact Fin.ext h

private lemma zmod_val_natCast_of_lt {n : ℕ} [NeZero n] {k : ℕ} (hk : k < n) :
    ((k : ZMod n)).val = k := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]

private lemma zmod_natCast_val {n : ℕ} [NeZero n] (a : ZMod n) : (a.val : ZMod n) = a :=
  zmod_val_inj (zmod_val_natCast_of_lt (zmod_val_lt a))

private lemma iterate_succ_apply {α : Type*} (f : α → α) (n : ℕ) (x : α) :
    Nat.iterate f (n + 1) x = f (Nat.iterate f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)

private lemma iterate_add_eq_of_fixed {α : Type*} (f : α → α) {x : α} {t : ℕ}
    (hfix : f (Nat.iterate f t x) = Nat.iterate f t x) :
    ∀ m : ℕ, Nat.iterate f (t + m) x = Nat.iterate f t x
  | 0 => rfl
  | m + 1 => by
    rw [← Nat.add_assoc, iterate_succ_apply, iterate_add_eq_of_fixed f hfix m, hfix]

private lemma finset_iterate_fixed {α : Type*} [Fintype α] (f : Finset α → Finset α)
    (hsub : ∀ S : Finset α, S ⊆ f S) (S₀ : Finset α) :
    f (Nat.iterate f (Fintype.card α) S₀) = Nat.iterate f (Fintype.card α) S₀ := by
  classical
  set N := Fintype.card α
  by_contra hne
  have hstep_ne : ∀ t ≤ N, f (Nat.iterate f t S₀) ≠ Nat.iterate f t S₀ := by
    intro t ht hfix
    have hEq : Nat.iterate f N S₀ = Nat.iterate f t S₀ := by
      have hN : N = t + (N - t) := (Nat.add_sub_of_le ht).symm
      rw [hN, iterate_add_eq_of_fixed f hfix (N - t)]
    rw [hEq] at hne
    exact hne hfix
  have hcard_ge : ∀ t ≤ N, t ≤ (Nat.iterate f t S₀).card := by
    intro t
    induction t with
    | zero => intro _; exact Nat.zero_le _
    | succ t ih =>
      intro ht
      have ht' : t ≤ N := Nat.le_of_succ_le ht
      have hssub : Nat.iterate f t S₀ ⊂ f (Nat.iterate f t S₀) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub _, (hstep_ne t ht').symm⟩
      have hlt : (Nat.iterate f t S₀).card < (Nat.iterate f (t + 1) S₀).card := by
        rw [iterate_succ_apply]
        exact Finset.card_lt_card hssub
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih ht') hlt)
  have hN_le : N ≤ (Nat.iterate f N S₀).card := hcard_ge N (le_refl N)
  have hssubN : Nat.iterate f N S₀ ⊂ f (Nat.iterate f N S₀) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub _, Ne.symm hne⟩
  have hltN : (Nat.iterate f N S₀).card < (f (Nat.iterate f N S₀)).card :=
    Finset.card_lt_card hssubN
  have hleN : (f (Nat.iterate f N S₀)).card ≤ N := Finset.card_le_univ _
  omega

private lemma levelSide_pos {s : ℕ} (hs : 0 < s) : ∀ j : ℕ, 0 < levelSide s j
  | 0 => hs
  | 1 => hs
  | m + 2 => by
    change 0 < (levelSide s (m + 1)) ^ 2
    exact Nat.pow_pos (levelSide_pos hs (m + 1))

private lemma levelSide_dvd_succ (s : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    levelSide s j ∣ levelSide s (j + 1) := by
  cases j with
  | zero => omega
  | succ m =>
    exact ⟨levelSide s (m + 1), by simp [levelSide, sq]⟩

private lemma levelSide_dvd_of_le (s : ℕ) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    levelSide s i ∣ levelSide s j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact dvd_refl _
    · have hij' : i ≤ j := Nat.le_of_lt_succ hlt
      exact dvd_trans (ih hij') (levelSide_dvd_succ s (le_trans hi hij'))

private lemma mul_add_div_of_lt {a ℓ r : ℕ} (hr : r < ℓ) : (a * ℓ + r) / ℓ = a := by
  have hℓ : 0 < ℓ := Nat.zero_lt_of_lt hr
  induction a with
  | zero => simp [Nat.div_eq_of_lt hr]
  | succ a ih =>
    have h1 : (a + 1) * ℓ + r = (a * ℓ + r) + ℓ := by ring
    rw [h1, Nat.add_div_right _ hℓ, ih]

private lemma mul_add_mod_of_lt {a ℓ r : ℕ} (hr : r < ℓ) : (a * ℓ + r) % ℓ = r := by
  induction a with
  | zero => simp [Nat.mod_eq_of_lt hr]
  | succ a ih =>
    have h1 : (a + 1) * ℓ + r = (a * ℓ + r) + ℓ := by ring
    rw [h1, Nat.add_mod_right, ih]

private lemma cubeSites_card {d L ℓ : ℕ} [NeZero L] [NeZero (L / ℓ)]
    (hℓ : 0 < ℓ) (hdvd : ℓ ∣ L) (q : Fin d → ZMod (L / ℓ)) :
    (cubeSites L ℓ q).card = ℓ ^ d := by
  let emb : (Fin d → Fin ℓ) → Torus d L :=
    fun r i => (((q i).val * ℓ + (r i).val : ℕ) : ZMod L)
  have hbound : ∀ (r : Fin d → Fin ℓ) (i : Fin d), (q i).val * ℓ + (r i).val < L := by
    intro r i
    have hq : (q i).val + 1 ≤ L / ℓ := Nat.succ_le_of_lt (zmod_val_lt (q i))
    calc (q i).val * ℓ + (r i).val
        < (q i).val * ℓ + ℓ := Nat.add_lt_add_left (r i).isLt _
      _ = ((q i).val + 1) * ℓ := by ring
      _ ≤ (L / ℓ) * ℓ := Nat.mul_le_mul_right ℓ hq
      _ = L := Nat.div_mul_cancel hdvd
  have hemb_val : ∀ (r : Fin d → Fin ℓ) (i : Fin d),
      (emb r i).val = (q i).val * ℓ + (r i).val :=
    fun r i => zmod_val_natCast_of_lt (hbound r i)
  have hinj : Function.Injective emb := by
    intro r₁ r₂ hEq
    funext i
    have hi : (emb r₁ i).val = (emb r₂ i).val := congrArg (fun x : Torus d L => (x i).val) hEq
    rw [hemb_val, hemb_val] at hi
    have hmod : ((q i).val * ℓ + (r₁ i).val) % ℓ = ((q i).val * ℓ + (r₂ i).val) % ℓ :=
      congrArg (· % ℓ) hi
    rw [mul_add_mod_of_lt (r₁ i).isLt, mul_add_mod_of_lt (r₂ i).isLt] at hmod
    exact Fin.ext hmod
  have hEqSet : cubeSites L ℓ q = (Finset.univ : Finset (Fin d → Fin ℓ)).image emb := by
    ext x
    simp only [cubeSites, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      let rx : Fin d → Fin ℓ := fun i => ⟨(x i).val % ℓ, Nat.mod_lt _ hℓ⟩
      refine ⟨rx, ?_⟩
      funext i
      apply zmod_val_inj
      rw [hemb_val rx i]
      change (q i).val * ℓ + (x i).val % ℓ = (x i).val
      rw [← hx i, Nat.mul_comm]
      exact Nat.div_add_mod (x i).val ℓ
    · rintro ⟨r, rfl⟩ i
      rw [hemb_val]
      exact mul_add_div_of_lt (r i).isLt
  rw [hEqSet, Finset.card_image_of_injective _ hinj]
  simp

private lemma blockChildren_nonempty {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hs : 0 < s) (hdiv : levelSide s k ∣ L)
    (B : GridBlock d s k L) (hB : 0 < B.1.val) :
    (blockChildren B).Nonempty := by
  let jPrev : Fin k := ⟨B.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) B.1.isLt⟩
  let ℓ₁ := levelSide s (jPrev.val + 1)
  let ℓ₂ := levelSide s (B.1.val + 1)
  let ratio := ℓ₂ / ℓ₁
  have hℓ₁ : 0 < ℓ₁ := levelSide_pos hs (jPrev.val + 1)
  have hEqSq : ℓ₂ = ℓ₁ * ℓ₁ := by
    have hj : B.1.val + 1 = jPrev.val + 2 := by dsimp [jPrev]; omega
    dsimp [ℓ₂, ℓ₁]
    rw [hj]
    simp [levelSide, sq]
  have hratio_eq : ratio = ℓ₁ := by
    dsimp [ratio]
    rw [hEqSq, Nat.mul_div_cancel _ hℓ₁]
  have hratio_pos : 0 < ratio := hratio_eq ▸ hℓ₁
  have hℓ₂_dvd : ℓ₂ ∣ L :=
    dvd_trans (levelSide_dvd_of_le s (by omega) B.1.isLt) hdiv
  have hdiv_eq : L / ℓ₁ = (L / ℓ₂) * ratio := by
    have hL : L = ((L / ℓ₂) * ratio) * ℓ₁ := by
      calc L = (L / ℓ₂) * ℓ₂ := (Nat.div_mul_cancel hℓ₂_dvd).symm
        _ = (L / ℓ₂) * (ratio * ℓ₁) := by rw [hratio_eq, hEqSq]
        _ = ((L / ℓ₂) * ratio) * ℓ₁ := by ring
    conv_lhs => rw [hL]
    exact Nat.mul_div_cancel _ hℓ₁
  let c : Torus d (L / ℓ₁) := fun i => (((B.2 i).val * ratio : ℕ) : ZMod (L / ℓ₁))
  have hc_val : ∀ i : Fin d, (c i).val = (B.2 i).val * ratio := by
    intro i
    apply zmod_val_natCast_of_lt
    rw [hdiv_eq]
    exact Nat.mul_lt_mul_of_pos_right (zmod_val_lt (B.2 i)) hratio_pos
  refine ⟨⟨jPrev, c⟩, ?_⟩
  simp only [blockChildren, dif_pos hB, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨rfl, fun i => ?_⟩
  rw [hc_val i]
  exact Nat.mul_div_cancel _ hratio_pos

private lemma blockSites_subset_of_mem_blockChildren {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hs : 0 < s) {B C : GridBlock d s k L} (hC : C ∈ blockChildren B) :
    blockSites C ⊆ blockSites B := by
  unfold blockChildren at hC
  split_ifs at hC with hB
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
    rcases C with ⟨jC, cC⟩
    rcases hC with ⟨hEq, hcoord⟩
    dsimp only at hEq
    subst hEq
    dsimp only at hcoord
    let jPrev : Fin k := ⟨B.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) B.1.isLt⟩
    have hEqSq : levelSide s (B.1.val + 1) =
        levelSide s (jPrev.val + 1) *
          (levelSide s (B.1.val + 1) / levelSide s (jPrev.val + 1)) := by
      have hj : B.1.val + 1 = jPrev.val + 2 := by dsimp [jPrev]; omega
      have hℓ₁ : 0 < levelSide s (jPrev.val + 1) := levelSide_pos hs _
      have hsq : levelSide s (B.1.val + 1) =
          levelSide s (jPrev.val + 1) * levelSide s (jPrev.val + 1) := by
        rw [hj]; simp [levelSide, sq]
      rw [hsq, Nat.mul_div_cancel _ hℓ₁]
    intro x hx
    simp only [blockSites, cubeSites, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro i
    calc (x i).val / levelSide s (B.1.val + 1)
        = (x i).val / (levelSide s (jPrev.val + 1) *
            (levelSide s (B.1.val + 1) / levelSide s (jPrev.val + 1))) := by rw [← hEqSq]
      _ = ((x i).val / levelSide s (jPrev.val + 1)) /
            (levelSide s (B.1.val + 1) / levelSide s (jPrev.val + 1)) :=
          (Nat.div_div_eq_div_mul _ _ _).symm
      _ = (cC i).val / (levelSide s (B.1.val + 1) / levelSide s (jPrev.val + 1)) := by rw [hx i]
      _ = (B.2 i).val := hcoord i
  · simp at hC

private def blockParent {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (C : GridBlock d s k L) (hC : C.1.val + 1 < k) : GridBlock d s k L :=
  let jNext : Fin k := ⟨C.1.val + 1, hC⟩
  let ratio := levelSide s (jNext.val + 1) / levelSide s (C.1.val + 1)
  ⟨jNext, fun i => (((C.2 i).val / ratio : ℕ) : ZMod (L / levelSide s (jNext.val + 1)))⟩

private lemma mem_blockChildren_blockParent {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hs : 0 < s) (hdiv : levelSide s k ∣ L)
    (C : GridBlock d s k L) (hC : C.1.val + 1 < k) :
    C ∈ blockChildren (blockParent C hC) := by
  rcases C with ⟨jC, cC⟩
  dsimp [blockParent] at hC ⊢
  let jNext : Fin k := ⟨jC.val + 1, hC⟩
  let ℓ₁ := levelSide s (jC.val + 1)
  let ℓ₂ := levelSide s (jNext.val + 1)
  let ratio := ℓ₂ / ℓ₁
  have hℓ₁ : 0 < ℓ₁ := levelSide_pos hs _
  have hEqSq : ℓ₂ = ℓ₁ * ℓ₁ := by
    dsimp [ℓ₂, ℓ₁, jNext]
    simp [levelSide, sq]
  have hratio_eq : ratio = ℓ₁ := by
    dsimp [ratio]; rw [hEqSq, Nat.mul_div_cancel _ hℓ₁]
  have hratio_pos : 0 < ratio := hratio_eq ▸ hℓ₁
  have hℓ₂_dvd : ℓ₂ ∣ L :=
    dvd_trans (levelSide_dvd_of_le s (by omega) jNext.isLt) hdiv
  have hdiv_eq : L / ℓ₁ = (L / ℓ₂) * ratio := by
    have hL : L = ((L / ℓ₂) * ratio) * ℓ₁ := by
      calc L = (L / ℓ₂) * ℓ₂ := (Nat.div_mul_cancel hℓ₂_dvd).symm
        _ = (L / ℓ₂) * (ratio * ℓ₁) := by rw [hratio_eq, hEqSq]
        _ = ((L / ℓ₂) * ratio) * ℓ₁ := by ring
    conv_lhs => rw [hL]
    exact Nat.mul_div_cancel _ hℓ₁
  let P : GridBlock d s k L := blockParent ⟨jC, cC⟩ hC
  change (⟨jC, cC⟩ : GridBlock d s k L) ∈ blockChildren P
  have hpos : 0 < P.1.val := by
    change 0 < jC.val + 1; omega
  unfold blockChildren
  rw [dif_pos hpos, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have hjEq : jC = ⟨P.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) P.1.isLt⟩ := by
    ext; change jC.val = jC.val + 1 - 1; omega
  refine ⟨hjEq, fun i => ?_⟩
  have hlt : (cC i).val / ratio < L / ℓ₂ := by
    rw [Nat.div_lt_iff_lt_mul hratio_pos, ← hdiv_eq]
    exact zmod_val_lt (cC i)
  have hp_val : (P.2 i).val = (cC i).val / ratio := zmod_val_natCast_of_lt hlt
  rw [hp_val]
  cases hjEq
  rfl

private def ancestorAtAux {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (q : Torus d (L / levelSide s 1)) :
    ∀ (m : ℕ) (hm : m < k), { B : GridBlock d s k L // B.1.val = m }
  | 0, hm => ⟨⟨⟨0, hm⟩, q⟩, rfl⟩
  | m + 1, hm =>
    let prev := ancestorAtAux q m (Nat.lt_of_succ_lt hm)
    ⟨blockParent prev.1 (by rw [prev.2]; exact hm), by
      change prev.1.1.val + 1 = m + 1
      rw [prev.2]⟩

private def ancestorAt {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (q : Torus d (L / levelSide s 1)) (m : ℕ) (hm : m < k) : GridBlock d s k L :=
  (ancestorAtAux q m hm).1

private lemma ancestorAt_level {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (q : Torus d (L / levelSide s 1)) (m : ℕ) (hm : m < k) :
    (ancestorAt q m hm).1.val = m :=
  (ancestorAtAux q m hm).2

private lemma ancestorAt_irrel {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (q : Torus d (L / levelSide s 1)) {m₁ m₂ : ℕ} (hEq : m₁ = m₂)
    (hm₁ : m₁ < k) (hm₂ : m₂ < k) :
    ancestorAt q m₁ hm₁ = ancestorAt q m₂ hm₂ := by
  subst hEq; rfl

private lemma ancestorAt_mem_children {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hs : 0 < s) (hdiv : levelSide s k ∣ L)
    (q : Torus d (L / levelSide s 1)) (m : ℕ) (hm : m + 1 < k) :
    ancestorAt q m (Nat.lt_of_succ_lt hm) ∈ blockChildren (ancestorAt q (m + 1) hm) := by
  dsimp [ancestorAt]
  exact mem_blockChildren_blockParent hs hdiv _ _

private lemma cubeSites_subset_ancestorAt {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hs : 0 < s) (hdiv : levelSide s k ∣ L)
    (q : Torus d (L / levelSide s 1)) :
    ∀ (m : ℕ) (hm : m < k),
      cubeSites L (levelSide s 1) q ⊆ blockSites (ancestorAt q m hm)
  | 0, _ => Finset.Subset.refl _
  | m + 1, hm =>
    Finset.Subset.trans
      (cubeSites_subset_ancestorAt hs hdiv q m (Nat.lt_of_succ_lt hm))
      (blockSites_subset_of_mem_blockChildren hs (ancestorAt_mem_children hs hdiv q m hm))

private lemma pickFirstBlock_mem {d s k L : ℕ}
    (cands : Finset (GridBlock d s k L)) (h : cands.Nonempty) :
    pickFirstBlock cands h ∈ cands := by
  dsimp only [pickFirstBlock]
  exact (Classical.choose_spec (Finset.mem_image.mp (Finset.min'_mem _ _))).1

private lemma readingStep_subset {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) (M : ℕ) (lbl : GridBlock d s k L → BlockLabel)
    (read : Finset (GridBlock d s k L)) :
    read ⊆ readingStep hk M lbl read := by
  unfold readingStep
  dsimp only
  split_ifs with h2 h3
  · exact Finset.subset_union_left
  · exact Finset.subset_union_left
  · exact Finset.Subset.refl _

private lemma initialRead_subset_runReading {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) (M : ℕ) (lbl : GridBlock d s k L → BlockLabel) :
    initialRead hk ⊆ runReading hk M lbl := by
  unfold runReading
  dsimp only
  suffices ∀ n : ℕ, initialRead hk ⊆ Nat.iterate (readingStep hk M lbl) n (initialRead hk) from
    this _
  intro n
  induction n with
  | zero => exact Finset.Subset.refl _
  | succ n ih =>
    rw [iterate_succ_apply]
    exact Finset.Subset.trans ih (readingStep_subset hk M lbl _)

private lemma runReading_fixed {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) (M : ℕ) (lbl : GridBlock d s k L → BlockLabel) :
    readingStep hk M lbl (runReading hk M lbl) = runReading hk M lbl :=
  finset_iterate_fixed (readingStep hk M lbl) (readingStep_subset hk M lbl) (initialRead hk)

private lemma runReading_no_r2 {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) (M : ℕ) (lbl : GridBlock d s k L → BlockLabel)
    {B : GridBlock d s k L} (hB : B ∈ runReading hk M lbl)
    (hpos : 0 < B.1.val) (hndeep : ¬ isDeepBlock (runReading hk M lbl) lbl B) :
    ∀ C ∈ blockChildren B, C ∈ runReading hk M lbl := by
  by_contra hnot
  push_neg at hnot
  rcases hnot with ⟨C₀, hC₀_mem, hC₀_not⟩
  have hfix := runReading_fixed hk M lbl
  set rd := runReading hk M lbl
  letI := Classical.decPred fun B' : GridBlock d s k L =>
    0 < B'.1.val ∧ ¬ isDeepBlock rd lbl B' ∧ ∃ C ∈ blockChildren B', C ∉ rd
  let r2Cands := rd.filter fun B' =>
    0 < B'.1.val ∧ ¬ isDeepBlock rd lbl B' ∧ ∃ C ∈ blockChildren B', C ∉ rd
  have hmem2 : B ∈ r2Cands := by
    simp only [r2Cands, Finset.mem_filter]
    exact ⟨hB, hpos, hndeep, C₀, hC₀_mem, hC₀_not⟩
  have h2 : r2Cands.Nonempty := ⟨B, hmem2⟩
  have hstep : readingStep hk M lbl rd = rd ∪ blockChildren (pickFirstBlock r2Cands h2) := by
    unfold readingStep
    dsimp only
    exact dif_pos h2
  have hpick : pickFirstBlock r2Cands h2 ∈ r2Cands := pickFirstBlock_mem r2Cands h2
  simp only [r2Cands, Finset.mem_filter] at hpick
  rcases hpick.2.2.2 with ⟨C₁, hC₁_mem, hC₁_not⟩
  have hC₁_in : C₁ ∈ readingStep hk M lbl rd := by
    rw [hstep]
    exact Finset.mem_union_right _ hC₁_mem
  rw [hfix] at hC₁_in
  exact hC₁_not hC₁_in

private lemma runReading_no_r3 {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hs : 0 < s) (hdiv : levelSide s k ∣ L)
    (hk : 0 < k) (M : ℕ) (lbl : GridBlock d s k L → BlockLabel)
    {B : GridBlock d s k L} (hdeep : isDeepBlock (runReading hk M lbl) lbl B) :
    letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk⟩
    ∀ q : Torus d (L / levelSide s 1),
      cubeSites L (levelSide s 1) q ⊆ blockSites B →
      ∀ q' ∈ contourCubes (cubeKindOf hk (runReading hk M lbl) lbl),
        ¬ (torusLinfDist q q' ≤ M) := by
  letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk⟩
  intro q hqsub q' hq' hle
  have hfix := runReading_fixed hk M lbl
  set rd := runReading hk M lbl
  letI := Classical.decPred fun B' : GridBlock d s k L =>
    0 < B'.1.val ∧ ¬ isDeepBlock rd lbl B' ∧ ∃ C ∈ blockChildren B', C ∉ rd
  let r2Cands := rd.filter fun B' =>
    0 < B'.1.val ∧ ¬ isDeepBlock rd lbl B' ∧ ∃ C ∈ blockChildren B', C ∉ rd
  have hr2_empty : ¬ r2Cands.Nonempty := by
    intro h2
    have hpick := pickFirstBlock_mem r2Cands h2
    simp only [r2Cands, Finset.mem_filter] at hpick
    rcases hpick with ⟨hB', hpos', hndeep', C₁, hC₁_mem, hC₁_not⟩
    exact hC₁_not (runReading_no_r2 hk M lbl hB' hpos' hndeep' C₁ hC₁_mem)
  let Cset := contourCubes (cubeKindOf hk rd lbl)
  letI := Classical.decPred fun B' : GridBlock d s k L =>
    isDeepBlock rd lbl B' ∧
      ∃ q₀ : Torus d (L / levelSide s 1),
        cubeSites L (levelSide s 1) q₀ ⊆ blockSites B' ∧
        ∃ q₁ ∈ Cset, torusLinfDist q₀ q₁ ≤ M
  let r3Cands := rd.filter fun B' =>
    isDeepBlock rd lbl B' ∧
      ∃ q₀ : Torus d (L / levelSide s 1),
        cubeSites L (levelSide s 1) q₀ ⊆ blockSites B' ∧
        ∃ q₁ ∈ Cset, torusLinfDist q₀ q₁ ≤ M
  have hmem3 : B ∈ r3Cands := by
    simp only [r3Cands, Finset.mem_filter]
    exact ⟨hdeep.2.1, hdeep, q, hqsub, q', hq', hle⟩
  have h3 : r3Cands.Nonempty := ⟨B, hmem3⟩
  have hstep : readingStep hk M lbl rd = rd ∪ blockChildren (pickFirstBlock r3Cands h3) := by
    unfold readingStep
    dsimp only
    rw [dif_neg hr2_empty, dif_pos h3]
  have hpick := pickFirstBlock_mem r3Cands h3
  simp only [r3Cands, Finset.mem_filter] at hpick
  have hpick_deep : isDeepBlock rd lbl (pickFirstBlock r3Cands h3) := hpick.2.1
  rcases blockChildren_nonempty hs hdiv (pickFirstBlock r3Cands h3) hpick_deep.1 with ⟨C₁, hC₁⟩
  have hC₁_not : C₁ ∉ rd := hpick_deep.2.2.2.1 C₁ hC₁
  have hC₁_in : C₁ ∈ readingStep hk M lbl rd := by
    rw [hstep]
    exact Finset.mem_union_right _ hC₁
  rw [hfix] at hC₁_in
  exact hC₁_not hC₁_in

private lemma exists_deep_ancestor_of_not_read {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hs : 0 < s) (hdiv : levelSide s k ∣ L)
    (hk : 0 < k) (M : ℕ) (lbl : GridBlock d s k L → BlockLabel)
    (q : Torus d (L / levelSide s 1))
    (hq : (⟨⟨0, hk⟩, q⟩ : GridBlock d s k L) ∉ runReading hk M lbl) :
    ∃ B : GridBlock d s k L,
      isDeepBlock (runReading hk M lbl) lbl B ∧
      cubeSites L (levelSide s 1) q ⊆ blockSites B := by
  set rd := runReading hk M lbl
  have hstep : ∀ (t m : ℕ) (hm : m < k), m + t = k - 1 →
      (∃ B : GridBlock d s k L,
        isDeepBlock rd lbl B ∧ cubeSites L (levelSide s 1) q ⊆ blockSites B) ∨
      ancestorAt q m hm ∈ rd := by
    intro t
    induction t with
    | zero =>
      intro m hm hmt
      right
      apply initialRead_subset_runReading hk M lbl
      simp only [initialRead, Finset.mem_filter, Finset.mem_univ, true_and]
      ext
      rw [ancestorAt_level]
      change m = k - 1
      omega
    | succ t ih =>
      intro m hm hmt
      have hm1 : m + 1 < k := by omega
      rcases ih (m + 1) hm1 (by omega) with hfound | hP_in
      · exact Or.inl hfound
      · by_cases hC_in : ancestorAt q m hm ∈ rd
        · exact Or.inr hC_in
        · left
          let P := ancestorAt q (m + 1) hm1
          refine ⟨P, ?_, cubeSites_subset_ancestorAt hs hdiv q (m + 1) hm1⟩
          by_contra hndeep
          have hP_pos : 0 < P.1.val := by
            change 0 < (ancestorAt q (m + 1) hm1).1.val
            rw [ancestorAt_level]; omega
          have hmem_ch : ancestorAt q m hm ∈ blockChildren P :=
            ancestorAt_mem_children hs hdiv q m hm1
          exact hC_in (runReading_no_r2 hk M lbl hP_in hP_pos hndeep _ hmem_ch)
  rcases hstep (k - 1) 0 hk (Nat.zero_add _) with hfound | h0_in
  · exact hfound
  · exfalso
    exact hq h0_in

private lemma leaf_isDeepBlock_iff {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) (M : ℕ) (b : ℝ) (W : Finset (Torus d L)) (B : GridBlock d s k L) :
    let lam := leafOf hk M b W
    isDeepBlock lam.read (fun B' => (lam.label B').getD .n) B ↔
      isDeepBlock (runReading hk M (blockLabelOf b W)) (blockLabelOf b W) B := by
  dsimp only [leafOf, isDeepBlock]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hlblB : (if B ∈ runReading hk M (blockLabelOf b W) then
        some (blockLabelOf b W B) else none).getD .n = blockLabelOf b W B := by
      rw [if_pos h2]; rfl
    rw [hlblB] at h3 h5
    refine ⟨h1, h2, h3, h4, fun c' hnbr hc' => ?_⟩
    have h5' := h5 c' hnbr hc'
    rw [if_pos hc'] at h5'
    exact h5'
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hlblB : (if B ∈ runReading hk M (blockLabelOf b W) then
        some (blockLabelOf b W B) else none).getD .n = blockLabelOf b W B := by
      rw [if_pos h2]; rfl
    rw [hlblB]
    refine ⟨h1, h2, h3, h4, fun c' hnbr hc' => ?_⟩
    rw [if_pos hc']
    exact h5 c' hnbr hc'

private lemma leafCubeKind_eq {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) (M : ℕ) (b : ℝ) (W : Finset (Torus d L)) :
    leafCubeKind (s := s) hk (leafOf (s := s) hk M b W) =
      cubeKindOf (s := s) hk (runReading (s := s) hk M (blockLabelOf b W)) (blockLabelOf b W) := by
  funext q
  unfold leafCubeKind
  change cubeKindOf (s := s) hk (runReading (s := s) hk M (blockLabelOf b W))
      (fun B => (if B ∈ runReading (s := s) hk M (blockLabelOf b W) then
        some (blockLabelOf b W B) else none).getD .n) q =
    cubeKindOf (s := s) hk (runReading (s := s) hk M (blockLabelOf b W)) (blockLabelOf b W) q
  set rd := runReading (s := s) hk M (blockLabelOf b W)
  set lbl1 : GridBlock d s k L → BlockLabel :=
    fun B => (if B ∈ rd then some (blockLabelOf b W B) else none).getD .n
  set lbl2 : GridBlock d s k L → BlockLabel := blockLabelOf b W
  unfold cubeKindOf
  by_cases hmem : (⟨⟨0, hk⟩, q⟩ : GridBlock d s k L) ∈ rd
  · rw [if_pos hmem, if_pos hmem]
    dsimp [lbl1, lbl2]
    rw [if_pos hmem]
    rfl
  · rw [if_neg hmem, if_neg hmem]
    let p1 : GridBlock d s k L → Prop := fun B =>
      isDeepBlock rd lbl1 B ∧ cubeSites L (levelSide s 1) q ⊆ blockSites B
    let p2 : GridBlock d s k L → Prop := fun B =>
      isDeepBlock rd lbl2 B ∧ cubeSites L (levelSide s 1) q ⊆ blockSites B
    letI : DecidablePred p1 := Classical.decPred p1
    letI : DecidablePred p2 := Classical.decPred p2
    have hfilt : rd.filter p1 = rd.filter p2 := by
      ext B
      simp only [Finset.mem_filter, p1, p2]
      constructor
      · rintro ⟨hB, hd1, hsub⟩
        exact ⟨hB, (leaf_isDeepBlock_iff (s := s) hk M b W B).mp hd1, hsub⟩
      · rintro ⟨hB, hd2, hsub⟩
        exact ⟨hB, (leaf_isDeepBlock_iff (s := s) hk M b W B).mpr hd2, hsub⟩
    change
      (if h : (rd.filter p1).Nonempty then lbl1 (Classical.choose h) else .n) =
      (if h : (rd.filter p2).Nonempty then lbl2 (Classical.choose h) else .n)
    rw [hfilt]
    split_ifs with hne
    · have hch_mem : Classical.choose hne ∈ rd :=
        (Finset.mem_filter.mp (Classical.choose_spec hne)).1
      dsimp [lbl1, lbl2]
      rw [if_pos hch_mem]
      rfl
    · rfl

private lemma cubeSites_nonempty {d L ℓ : ℕ} [NeZero L]
    (hℓ : 0 < ℓ) (hdvd : ℓ ∣ L) (q : Fin d → ZMod (L / ℓ)) :
    (cubeSites L ℓ q).Nonempty := by
  have hdiv0 : NeZero (L / ℓ) := ⟨by
    intro h0
    have hL : L = (L / ℓ) * ℓ := (Nat.div_mul_cancel hdvd).symm
    rw [h0, zero_mul] at hL
    exact NeZero.ne L hL⟩
  rw [← Finset.card_pos, @cubeSites_card d L ℓ _ hdiv0 hℓ hdvd q]
  exact Nat.pow_pos hℓ

private lemma cubeSites_disjoint_of_ne {d L ℓ : ℕ} [NeZero L] [NeZero (L / ℓ)]
    {q₁ q₂ : Fin d → ZMod (L / ℓ)} (hne : q₁ ≠ q₂) :
    Disjoint (cubeSites L ℓ q₁) (cubeSites L ℓ q₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  funext i
  simp only [cubeSites, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
  exact zmod_val_inj ((hx₁ i).symm.trans (hx₂ i))

private lemma blockSites_nested_or_disjoint {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hs : 0 < s) {B₁ B₂ : GridBlock d s k L} (hle : B₁.1.val ≤ B₂.1.val) :
    blockSites B₁ ⊆ blockSites B₂ ∨ Disjoint (blockSites B₁) (blockSites B₂) := by
  by_cases hdisj : Disjoint (blockSites B₁) (blockSites B₂)
  · exact Or.inr hdisj
  · left
    rw [Finset.not_disjoint_iff] at hdisj
    rcases hdisj with ⟨x₀, hx₁, hx₂⟩
    have hdvd : levelSide s (B₁.1.val + 1) ∣ levelSide s (B₂.1.val + 1) :=
      levelSide_dvd_of_le s (by omega) (by omega)
    rcases hdvd with ⟨r, hr⟩
    intro x hx
    simp only [blockSites, cubeSites, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂ hx ⊢
    intro i
    calc (x i).val / levelSide s (B₂.1.val + 1)
        = (x i).val / (levelSide s (B₁.1.val + 1) * r) := by rw [hr]
      _ = ((x i).val / levelSide s (B₁.1.val + 1)) / r := (Nat.div_div_eq_div_mul _ _ _).symm
      _ = (B₁.2 i).val / r := by rw [hx i]
      _ = ((x₀ i).val / levelSide s (B₁.1.val + 1)) / r := by rw [← hx₁ i]
      _ = (x₀ i).val / (levelSide s (B₁.1.val + 1) * r) := Nat.div_div_eq_div_mul _ _ _
      _ = (x₀ i).val / levelSide s (B₂.1.val + 1) := by rw [← hr]
      _ = (B₂.2 i).val := hx₂ i

private lemma blockSites_eq_iff {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hd : 1 ≤ d) (hs : 1 < s) (hdiv : levelSide s k ∣ L)
    {B₁ B₂ : GridBlock d s k L} :
    blockSites B₁ = blockSites B₂ ↔ B₁ = B₂ := by
  refine ⟨fun hEq => ?_, fun h => h ▸ rfl⟩
  have hs_pos : 0 < s := by omega
  have hℓ₁_pos : 0 < levelSide s (B₁.1.val + 1) := levelSide_pos hs_pos _
  have hℓ₂_pos : 0 < levelSide s (B₂.1.val + 1) := levelSide_pos hs_pos _
  have hℓ₁_dvd : levelSide s (B₁.1.val + 1) ∣ L :=
    dvd_trans (levelSide_dvd_of_le s (by omega) B₁.1.isLt) hdiv
  have hℓ₂_dvd : levelSide s (B₂.1.val + 1) ∣ L :=
    dvd_trans (levelSide_dvd_of_le s (by omega) B₂.1.isLt) hdiv
  have hcard : levelSide s (B₁.1.val + 1) ^ d = levelSide s (B₂.1.val + 1) ^ d := by
    have hc := congrArg Finset.card hEq
    unfold blockSites at hc
    rwa [cubeSites_card hℓ₁_pos hℓ₁_dvd B₁.2, cubeSites_card hℓ₂_pos hℓ₂_dvd B₂.2] at hc
  have hℓ_eq : levelSide s (B₁.1.val + 1) = levelSide s (B₂.1.val + 1) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    ·exact absurd hcard (ne_of_lt (Nat.pow_lt_pow_left hlt (by omega)))
    ·exact absurd hcard (ne_of_gt (Nat.pow_lt_pow_left hgt (by omega)))
  have hside_gt1 : ∀ m : ℕ, 1 < levelSide s m := by
    intro m
    induction m with
    | zero => exact hs
    | succ m ih =>
      cases m with
      | zero => exact hs
      | succ n =>
        change 1 < (levelSide s (n + 1)) ^ 2
        nlinarith
  have hside_strict : ∀ {a b : ℕ}, 1 ≤ a → a < b → levelSide s a < levelSide s b := by
    intro a b ha hab
    induction b with
    | zero => omega
    | succ b ih =>
      have hgt : 1 < levelSide s b := hside_gt1 b
      have hlt_succ : levelSide s b < levelSide s (b + 1) := by
        cases b with
        | zero => omega
        | succ n =>
          change levelSide s (n + 1) < (levelSide s (n + 1)) ^ 2
          nlinarith
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt'
      · exact hlt_succ
      · exact lt_trans (ih hlt') hlt_succ
  have hj_eq : B₁.1 = B₂.1 := by
    ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hℓ_eq (ne_of_lt (hside_strict (by omega) (Nat.succ_lt_succ hlt)))
    · exact absurd hℓ_eq (ne_of_gt (hside_strict (by omega) (Nat.succ_lt_succ hgt)))
  rcases B₁ with ⟨j₁, c₁⟩
  rcases B₂ with ⟨j₂, c₂⟩
  dsimp only at hj_eq
  subst hj_eq
  have hne_sites : (blockSites (⟨j₁, c₁⟩ : GridBlock d s k L)).Nonempty :=
    cubeSites_nonempty hℓ₁_pos hℓ₁_dvd c₁
  by_contra hc_ne
  have hc_ne' : c₁ ≠ c₂ := fun h => hc_ne (congrArg _ h)
  have hdisj := cubeSites_disjoint_of_ne (L := L) (ℓ := levelSide s (j₁.val + 1)) hc_ne'
  change Disjoint (blockSites (⟨j₁, c₁⟩ : GridBlock d s k L))
    (blockSites (⟨j₁, c₂⟩ : GridBlock d s k L)) at hdisj
  rw [← hEq, Finset.disjoint_self_iff_empty] at hdisj
  exact hne_sites.ne_empty hdisj

private lemma blockParent_of_mem_blockChildren {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hd : 1 ≤ d) (hs : 1 < s) (hdiv : levelSide s k ∣ L)
    {P C : GridBlock d s k L} (hC : C ∈ blockChildren P) :
    ∃ hlt : C.1.val + 1 < k, blockParent C hlt = P := by
  have hs_pos : 0 < s := by omega
  have hsub1 : blockSites C ⊆ blockSites P := blockSites_subset_of_mem_blockChildren hs_pos hC
  unfold blockChildren at hC
  split_ifs at hC with hP
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
    rcases hC with ⟨hEq, _⟩
    have hlevel : C.1.val + 1 = P.1.val := by
      have hv := congrArg Fin.val hEq
      dsimp only at hv
      omega
    have hlt : C.1.val + 1 < k := hlevel ▸ P.1.isLt
    refine ⟨hlt, ?_⟩
    have hsub2 : blockSites C ⊆ blockSites (blockParent C hlt) :=
      blockSites_subset_of_mem_blockChildren hs_pos (mem_blockChildren_blockParent hs_pos hdiv C hlt)
    have hC_ne : (blockSites C).Nonempty := by
      have hℓ_pos : 0 < levelSide s (C.1.val + 1) := levelSide_pos hs_pos _
      have hℓ_dvd : levelSide s (C.1.val + 1) ∣ L :=
        dvd_trans (levelSide_dvd_of_le s (by omega) C.1.isLt) hdiv
      exact cubeSites_nonempty hℓ_pos hℓ_dvd C.2
    have hP_lvl : (blockParent C hlt).1 = P.1 := by
      ext; change C.1.val + 1 = P.1.val; exact hlevel
    cases hP' : blockParent C hlt with
    | mk jP' cP' =>
      cases P with
      | mk jP cP =>
        rw [hP'] at hP_lvl hsub2
        dsimp only at hP_lvl
        subst hP_lvl
        congr 1
        by_contra hc_ne
        have hdisj := cubeSites_disjoint_of_ne (L := L) (ℓ := levelSide s (jP'.val + 1)) hc_ne
        rcases hC_ne with ⟨x, hx⟩
        exact Finset.disjoint_left.mp hdisj (hsub2 hx) (hsub1 hx)
  · simp at hC

private def ParentClosed {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (rd : Finset (GridBlock d s k L)) : Prop :=
  ∀ C ∈ rd, ∀ hC : C.1.val + 1 < k, blockParent C hC ∈ rd

private lemma parentClosed_initialRead {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) : ParentClosed (initialRead (d := d) (s := s) (L := L) hk) := by
  intro C hC hlt
  simp only [initialRead, Finset.mem_filter, Finset.mem_univ, true_and] at hC
  have hv : C.1.val = k - 1 := congrArg Fin.val hC
  omega

private lemma readingStep_cases {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) (M : ℕ) (lbl : GridBlock d s k L → BlockLabel)
    (rd : Finset (GridBlock d s k L)) :
    readingStep hk M lbl rd = rd ∨
      ∃ P ∈ rd, readingStep hk M lbl rd = rd ∪ blockChildren P := by
  letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk⟩
  let p2 : GridBlock d s k L → Prop := fun B =>
    0 < B.1.val ∧ ¬ isDeepBlock rd lbl B ∧ ∃ C ∈ blockChildren B, C ∉ rd
  letI : DecidablePred p2 := Classical.decPred p2
  let r2Cands := rd.filter p2
  by_cases h2 : r2Cands.Nonempty
  · right
    have hstep : readingStep hk M lbl rd = rd ∪ blockChildren (pickFirstBlock r2Cands h2) := by
      unfold readingStep; dsimp only; exact dif_pos h2
    exact ⟨pickFirstBlock r2Cands h2, (Finset.mem_filter.mp (pickFirstBlock_mem r2Cands h2)).1, hstep⟩
  · let kind := cubeKindOf hk rd lbl
    let C := contourCubes kind
    let p3 : GridBlock d s k L → Prop := fun B =>
      isDeepBlock rd lbl B ∧
        ∃ q : Torus d (L / levelSide s 1),
          cubeSites L (levelSide s 1) q ⊆ blockSites B ∧
          ∃ q' ∈ C, torusLinfDist q q' ≤ M
    letI : DecidablePred p3 := Classical.decPred p3
    let r3Cands := rd.filter p3
    by_cases h3 : r3Cands.Nonempty
    · right
      have hstep : readingStep hk M lbl rd = rd ∪ blockChildren (pickFirstBlock r3Cands h3) := by
        unfold readingStep; dsimp only; rw [dif_neg h2, dif_pos h3]
      exact ⟨pickFirstBlock r3Cands h3, (Finset.mem_filter.mp (pickFirstBlock_mem r3Cands h3)).1, hstep⟩
    · left
      unfold readingStep; dsimp only; rw [dif_neg h2, dif_neg h3]

private lemma parentClosed_readingStep {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hd : 1 ≤ d) (hs : 1 < s) (hdiv : levelSide s k ∣ L)
    (hk : 0 < k) (M : ℕ) (lbl : GridBlock d s k L → BlockLabel)
    {rd : Finset (GridBlock d s k L)} (hPC : ParentClosed rd) :
    ParentClosed (readingStep hk M lbl rd) := by
  rcases readingStep_cases hk M lbl rd with hEq | ⟨P, hP_in, hEq⟩
  · rw [hEq]; exact hPC
  · rw [hEq]
    intro C hC hlt
    rcases Finset.mem_union.mp hC with hC_old | hC_new
    · exact Finset.mem_union_left _ (hPC C hC_old hlt)
    · rcases blockParent_of_mem_blockChildren hd hs hdiv hC_new with ⟨hlt', hPeq⟩
      have hEqP : blockParent C hlt = P := hPeq
      rw [hEqP]
      exact Finset.mem_union_left _ hP_in

private lemma parentClosed_iterate {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hd : 1 ≤ d) (hs : 1 < s) (hdiv : levelSide s k ∣ L)
    (hk : 0 < k) (M : ℕ) (lbl : GridBlock d s k L → BlockLabel) (t : ℕ) :
    ParentClosed (Nat.iterate (readingStep hk M lbl) t (initialRead hk)) := by
  induction t with
  | zero => exact parentClosed_initialRead hk
  | succ t ih =>
    rw [iterate_succ_apply]
    exact parentClosed_readingStep hd hs hdiv hk M lbl ih

private lemma parentClosed_runReading {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hd : 1 ≤ d) (hs : 1 < s) (hdiv : levelSide s k ∣ L)
    (hk : 0 < k) (M : ℕ) (lbl : GridBlock d s k L → BlockLabel) :
    ParentClosed (runReading hk M lbl) :=
  parentClosed_iterate hd hs hdiv hk M lbl _

private lemma ancestor_in_of_parentClosed {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hs : 0 < s) (hdiv : levelSide s k ∣ L)
    {rd : Finset (GridBlock d s k L)} (hPC : ParentClosed rd)
    {B : GridBlock d s k L} (hB : B ∈ rd) :
    ∀ (t : ℕ) (ht : B.1.val + t < k),
      ∃ A : GridBlock d s k L,
        A ∈ rd ∧ A.1.val = B.1.val + t ∧ blockSites B ⊆ blockSites A
  | 0, _ => ⟨B, hB, rfl, Finset.Subset.refl _⟩
  | t + 1, ht => by
    rcases ancestor_in_of_parentClosed hs hdiv hPC hB t (Nat.lt_of_succ_lt ht) with
      ⟨A₀, hA₀_in, hA₀_lvl, hA₀_sub⟩
    have hA₀_lt : A₀.1.val + 1 < k := by omega
    let A₁ := blockParent A₀ hA₀_lt
    have hA₁_in : A₁ ∈ rd := hPC A₀ hA₀_in hA₀_lt
    have hA₁_sub : blockSites A₀ ⊆ blockSites A₁ :=
      blockSites_subset_of_mem_blockChildren hs (mem_blockChildren_blockParent hs hdiv A₀ hA₀_lt)
    refine ⟨A₁, hA₁_in, ?_, Finset.Subset.trans hA₀_sub hA₁_sub⟩
    change A₀.1.val + 1 = B.1.val + (t + 1)
    omega

private lemma deepBlocks_disjoint_of_parentClosed {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hs : 0 < s) (hdiv : levelSide s k ∣ L)
    {rd : Finset (GridBlock d s k L)} (hPC : ParentClosed rd)
    {lbl : GridBlock d s k L → BlockLabel}
    {B₁ B₂ : GridBlock d s k L}
    (h1 : isDeepBlock rd lbl B₁) (h2 : isDeepBlock rd lbl B₂) (hne : B₁ ≠ B₂) :
    Disjoint (blockSites B₁) (blockSites B₂) := by
  have haux : ∀ {X Y : GridBlock d s k L},
      isDeepBlock rd lbl X → isDeepBlock rd lbl Y → X ≠ Y → X.1.val ≤ Y.1.val →
      Disjoint (blockSites X) (blockSites Y) := by
    intro X Y hX hY hXY hle
    rcases Nat.eq_or_lt_of_le hle with hEq | hlt
    · have hj : X.1 = Y.1 := Fin.ext hEq
      rcases X with ⟨jX, cX⟩
      rcases Y with ⟨jY, cY⟩
      dsimp only at hj
      subst hj
      have hc : cX ≠ cY := fun h => hXY (congrArg _ h)
      exact cubeSites_disjoint_of_ne hc
    · by_contra hndisj
      rcases blockSites_nested_or_disjoint hs hle with hsubXY | hdisj
      · have ht : X.1.val + (Y.1.val - 1 - X.1.val) < k := by
          have := Y.1.isLt; omega
        rcases ancestor_in_of_parentClosed hs hdiv hPC hX.2.1 (Y.1.val - 1 - X.1.val) ht with
          ⟨A, hA_in, hA_lvl, hXA_sub⟩
        have hA_lt : A.1.val + 1 < k := by have := Y.1.isLt; omega
        let P := blockParent A hA_lt
        have hAP_ch : A ∈ blockChildren P := mem_blockChildren_blockParent hs hdiv A hA_lt
        have hXP_sub : blockSites X ⊆ blockSites P :=
          Finset.Subset.trans hXA_sub (blockSites_subset_of_mem_blockChildren hs hAP_ch)
        have hPY_lvl : P.1 = Y.1 := by
          ext; change A.1.val + 1 = Y.1.val; omega
        have hX_ne : (blockSites X).Nonempty := by
          have hℓ_pos : 0 < levelSide s (X.1.val + 1) := levelSide_pos hs _
          have hℓ_dvd : levelSide s (X.1.val + 1) ∣ L :=
            dvd_trans (levelSide_dvd_of_le s (by omega) X.1.isLt) hdiv
          exact cubeSites_nonempty hℓ_pos hℓ_dvd X.2
        have hPY_eq : P = Y := by
          rcases P with ⟨jP, cP⟩
          rcases Y with ⟨jY, cY⟩
          dsimp only at hPY_lvl
          subst hPY_lvl
          congr 1
          by_contra hc_ne
          have hdisjPY := cubeSites_disjoint_of_ne (L := L) (ℓ := levelSide s (jP.val + 1)) hc_ne
          rcases hX_ne with ⟨x, hx⟩
          exact Finset.disjoint_left.mp hdisjPY (hXP_sub hx) (hsubXY hx)
        rw [hPY_eq] at hAP_ch
        exact hY.2.2.2.1 A hAP_ch hA_in
      · exact hndisj hdisj
  rcases le_total B₁.1.val B₂.1.val with hle | hle
  · exact haux h1 h2 hne hle
  · exact (haux h2 h1 hne.symm hle).symm

private lemma cubeKindOf_eq_of_deep_of_parentClosed {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hs : 0 < s) (hdiv : levelSide s k ∣ L)
    (hk : 0 < k) {rd : Finset (GridBlock d s k L)} (hPC : ParentClosed rd)
    {lbl : GridBlock d s k L → BlockLabel}
    {B : GridBlock d s k L} (hdeep : isDeepBlock rd lbl B)
    {q : Torus d (L / levelSide s 1)}
    (hq : cubeSites L (levelSide s 1) q ⊆ blockSites B) :
    cubeKindOf hk rd lbl q = lbl B := by
  letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk⟩
  have hq_ne : (cubeSites L (levelSide s 1) q).Nonempty := by
    have hℓ_dvd : levelSide s 1 ∣ L :=
      dvd_trans (levelSide_dvd_of_le s (le_refl 1) hk) hdiv
    have hℓ_pos : 0 < levelSide s 1 := levelSide_pos hs 1
    exact cubeSites_nonempty hℓ_pos hℓ_dvd q
  let B0 : GridBlock d s k L := ⟨⟨0, hk⟩, q⟩
  have hB0_lvl : B0.1.val = 0 := rfl
  have hB0_not : B0 ∉ rd := by
    intro hB0_in
    have ht : B0.1.val + (B.1.val - 1) < k := by
      rw [hB0_lvl]; have := hdeep.1; have := B.1.isLt; omega
    rcases ancestor_in_of_parentClosed hs hdiv hPC hB0_in (B.1.val - 1) ht with
      ⟨A, hA_in, hA_lvl, hB0A_sub⟩
    have hA_lt : A.1.val + 1 < k := by
      rw [hB0_lvl] at hA_lvl; have := hdeep.1; have := B.1.isLt; omega
    have hAP_ch : A ∈ blockChildren (blockParent A hA_lt) :=
      mem_blockChildren_blockParent hs hdiv A hA_lt
    have hqP_sub : cubeSites L (levelSide s 1) q ⊆ blockSites (blockParent A hA_lt) :=
      Finset.Subset.trans hB0A_sub (blockSites_subset_of_mem_blockChildren hs hAP_ch)
    have hPB_lvl : (blockParent A hA_lt).1 = B.1 := by
      ext; change A.1.val + 1 = B.1.val
      rw [hB0_lvl] at hA_lvl; have := hdeep.1; omega
    have hPB_eq : blockParent A hA_lt = B := by
      cases hP : blockParent A hA_lt with
      | mk jP cP =>
        cases B with
        | mk jB cB =>
          rw [hP] at hPB_lvl hqP_sub
          dsimp only at hPB_lvl
          subst hPB_lvl
          congr 1
          by_contra hc_ne
          have hdisj := cubeSites_disjoint_of_ne (L := L) (ℓ := levelSide s (jP.val + 1)) hc_ne
          rcases hq_ne with ⟨x, hx⟩
          exact Finset.disjoint_left.mp hdisj (hqP_sub hx) (hq hx)
    rw [hPB_eq] at hAP_ch
    exact hdeep.2.2.2.1 A hAP_ch hA_in
  unfold cubeKindOf
  dsimp only
  rw [if_neg hB0_not]
  let p : GridBlock d s k L → Prop := fun B' =>
    isDeepBlock rd lbl B' ∧ cubeSites L (levelSide s 1) q ⊆ blockSites B'
  letI : DecidablePred p := Classical.decPred p
  let anc := rd.filter p
  have hB_anc : B ∈ anc := Finset.mem_filter.mpr ⟨hdeep.2.1, hdeep, hq⟩
  have hne : anc.Nonempty := ⟨B, hB_anc⟩
  change (if h : anc.Nonempty then lbl (Classical.choose h) else .n) = lbl B
  rw [dif_pos hne]
  have hch : Classical.choose hne ∈ anc := Classical.choose_spec hne
  rcases Finset.mem_filter.mp hch with ⟨_, hch_deep, hch_sub⟩
  have hEq : Classical.choose hne = B := by
    by_contra hneB
    have hdisj := deepBlocks_disjoint_of_parentClosed hs hdiv hPC hch_deep hdeep hneB
    rcases hq_ne with ⟨x, hx⟩
    exact Finset.disjoint_left.mp hdisj (hch_sub hx) (hq hx)
  rw [hEq]

private lemma levelThresh_bounds {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1 / 16)
    {j : ℕ} (hj : 1 ≤ j) :
    0 < levelThresh b j ∧ levelThresh b j ≤ 2 * b ∧ levelThresh b j < 1 - levelThresh b j := by
  unfold levelThresh
  have hz : 1 - (j : ℤ) = -(((j - 1 : ℕ) : ℤ)) := by omega
  rw [hz, zpow_neg, zpow_natCast]
  have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (j - 1) :=
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (j - 1) := by positivity
  have hinv_pos : (0 : ℝ) < ((2 : ℝ) ^ (j - 1))⁻¹ := inv_pos.mpr hpow_pos
  have hinv_le : ((2 : ℝ) ^ (j - 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow_ge
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-! ### Private Helpers for Lemma 5.1 -/

private lemma gridNeighbor_symm {d m : ℕ} {c c' : Fin d → ZMod m}
    (h : gridNeighbor c c') : gridNeighbor c' c := by
  refine ⟨h.1.symm, fun j => ?_⟩
  rcases h.2 j with h1 | h2 | h3
  · exact Or.inl h1.symm
  · exact Or.inr (Or.inr h2)
  · exact Or.inr (Or.inl h3)

private lemma torusLinfDist_symm {d m : ℕ} [NeZero m] (x y : Torus d m) :
    torusLinfDist x y = torusLinfDist y x := by
  unfold torusLinfDist zmodDist
  congr 1
  funext j
  rw [Nat.min_comm]

private lemma card_linfBall_le {d m : ℕ} [NeZero m] (q' : Torus d m) (r : ℕ) :
    (Finset.univ.filter fun q : Torus d m => torusLinfDist q' q ≤ r).card ≤ (2 * r + 1) ^ d := by
  let f : (Fin d → Fin (2 * r + 1)) → Torus d m :=
    fun δ i => q' i + ((δ i).val : ZMod m) - (r : ZMod m)
  have hsub : (Finset.univ.filter fun q : Torus d m => torusLinfDist q' q ≤ r) ⊆
      (Finset.univ : Finset (Fin d → Fin (2 * r + 1))).image f := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, torusLinfDist,
      Finset.sup_le_iff] at hq
    have hex : ∀ i : Fin d, ∃ k : Fin (2 * r + 1),
        q' i + (k.val : ZMod m) - (r : ZMod m) = q i := by
      intro i
      have hi := hq i trivial
      unfold zmodDist at hi
      rcases min_le_iff.mp hi with h1 | h2
      · let t := (q' i - q i).val
        have ht_le : t ≤ r := h1
        have ht_cast : (t : ZMod m) = q' i - q i := zmod_natCast_val (q' i - q i)
        refine ⟨⟨r - t, by omega⟩, ?_⟩
        dsimp only
        have hr_eq : ((r - t : ℕ) : ZMod m) + (t : ZMod m) = (r : ZMod m) := by
          rw [← Nat.cast_add, Nat.sub_add_cancel ht_le]
        rw [ht_cast] at hr_eq
        linear_combination hr_eq
      · let t := (q i - q' i).val
        have ht_le : t ≤ r := h2
        have ht_cast : (t : ZMod m) = q i - q' i := zmod_natCast_val (q i - q' i)
        refine ⟨⟨r + t, by omega⟩, ?_⟩
        dsimp only
        rw [Nat.cast_add, ht_cast]
        ring
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun i => Classical.choose (hex i), ?_⟩
    funext i
    exact Classical.choose_spec (hex i)
  calc (Finset.univ.filter fun q : Torus d m => torusLinfDist q' q ≤ r).card
      ≤ ((Finset.univ : Finset (Fin d → Fin (2 * r + 1))).image f).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin d → Fin (2 * r + 1))).card := Finset.card_image_le
    _ = (2 * r + 1) ^ d := by simp

private lemma lemma_5_1_part_c {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk0 : 0 < k) (lam : Leaf d s k L) (r : ℕ) (hr : 1 ≤ r) :
    letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
    ((Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
        contourDist (leafCubeKind hk0 lam) q ≤ (r : WithTop ℕ)).card : ℝ) ≤
      ((2 * 3 ^ d : ℕ) : ℝ) * ((r : ℝ) ^ d) * (payCount hk0 lam : ℝ) := by
  letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
  set kind := leafCubeKind hk0 lam
  set S := contourCubes kind
  set F := Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
    contourDist kind q ≤ (r : WithTop ℕ)
  by_cases hS : S.Nonempty
  · have hF_sub : F ⊆ S.biUnion (fun q' =>
        Finset.univ.filter fun q => torusLinfDist q' q ≤ r) := by
      intro q hq
      have hq' : contourDist kind q ≤ (r : WithTop ℕ) := (Finset.mem_filter.mp hq).2
      unfold contourDist at hq'
      dsimp only at hq'
      rw [dif_pos hS] at hq'
      have hmin_le : (S.image (fun q' => torusLinfDist q q')).min' (hS.image _) ≤ r := by
        exact_mod_cast hq'
      have hmin_mem : (S.image (fun q' => torusLinfDist q q')).min' (hS.image _) ∈
          S.image (fun q' => torusLinfDist q q') := Finset.min'_mem _ _
      rcases Finset.mem_image.mp hmin_mem with ⟨q', hq'S, hq'eq⟩
      rw [← hq'eq] at hmin_le
      rw [Finset.mem_biUnion]
      refine ⟨q', hq'S, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [torusLinfDist_symm]
    have hF_card : F.card ≤ S.card * (3 * r) ^ d := by
      calc F.card
          ≤ (S.biUnion (fun q' =>
              Finset.univ.filter fun q => torusLinfDist q' q ≤ r)).card :=
            Finset.card_le_card hF_sub
        _ ≤ ∑ q' ∈ S, (Finset.univ.filter fun q => torusLinfDist q' q ≤ r).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _q' ∈ S, (2 * r + 1) ^ d :=
            Finset.sum_le_sum fun q' _ => card_linfBall_le q' r
        _ = S.card * (2 * r + 1) ^ d := by simp
        _ ≤ S.card * (3 * r) ^ d :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
    let Nset := Finset.univ.filter fun q : Torus d (L / levelSide s 1) => kind q = .n
    let EHset := (Finset.univ ×ˢ Finset.univ).filter
      fun p : Torus d (L / levelSide s 1) × Torus d (L / levelSide s 1) =>
        gridNeighbor p.1 p.2 ∧ kind p.1 = .e ∧ kind p.2 = .h
    have hS_sub : S ⊆ (Nset ∪ EHset.image Prod.fst) ∪ EHset.image Prod.snd := by
      intro q hq
      simp only [S, contourCubes, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with hn | ⟨he, q', hnbr, hh⟩ | ⟨hh, q', hnbr, he⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_image.mpr ⟨(q, q'), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hnbr, he, hh⟩, rfl⟩
      · refine Finset.mem_union_right _ ?_
        exact Finset.mem_image.mpr ⟨(q', q), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            gridNeighbor_symm hnbr, he, hh⟩, rfl⟩
    have hS_card : S.card ≤ 2 * payCount hk0 lam := by
      have hpay : payCount hk0 lam = Nset.card + EHset.card := rfl
      calc S.card
          ≤ ((Nset ∪ EHset.image Prod.fst) ∪ EHset.image Prod.snd).card :=
            Finset.card_le_card hS_sub
        _ ≤ (Nset ∪ EHset.image Prod.fst).card + (EHset.image Prod.snd).card :=
            Finset.card_union_le _ _
        _ ≤ Nset.card + (EHset.image Prod.fst).card + (EHset.image Prod.snd).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ Nset.card + EHset.card + EHset.card := by
            gcongr <;> exact Finset.card_image_le
        _ ≤ 2 * (Nset.card + EHset.card) := by omega
        _ = 2 * payCount hk0 lam := by rw [hpay]
    have hnat : F.card ≤ (2 * 3 ^ d) * (r ^ d) * payCount hk0 lam := by
      calc F.card
          ≤ S.card * (3 * r) ^ d := hF_card
        _ ≤ (2 * payCount hk0 lam) * (3 * r) ^ d := Nat.mul_le_mul_right _ hS_card
        _ = (2 * 3 ^ d) * (r ^ d) * payCount hk0 lam := by rw [Nat.mul_pow]; ring
    exact_mod_cast hnat
  · have hF_empty : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      have hq' : contourDist kind q ≤ (r : WithTop ℕ) := (Finset.mem_filter.mp hq).2
      unfold contourDist at hq'
      dsimp only at hq'
      rw [dif_neg hS, top_le_iff] at hq'
      exact WithTop.coe_ne_top hq'
    rw [hF_empty, Finset.card_empty, Nat.cast_zero]
    positivity

/-! ### Density Bounds, Subcube Embeddings, Connectivity, and Proofs of Parts (a) and (b) -/

private lemma blockChildren_biUnion_blockSites {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hs : 0 < s) (hdiv : levelSide s k ∣ L)
    (B : GridBlock d s k L) (hB : 0 < B.1.val) :
    (blockChildren B).biUnion blockSites = blockSites B := by
  apply Finset.Subset.antisymm
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩
    exact blockSites_subset_of_mem_blockChildren hs hC hxC
  · intro x hx
    let jPrev : Fin k := ⟨B.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) B.1.isLt⟩
    let ℓ₁ := levelSide s (jPrev.val + 1)
    let ℓ₂ := levelSide s (B.1.val + 1)
    let ratio := ℓ₂ / ℓ₁
    have hℓ₁_pos : 0 < ℓ₁ := levelSide_pos hs _
    have hEqSq : ℓ₂ = ℓ₁ * ℓ₁ := by
      have hj : B.1.val + 1 = jPrev.val + 2 := by dsimp [jPrev]; omega
      dsimp [ℓ₂, ℓ₁]; rw [hj]; simp [levelSide, sq]
    have hratio_eq : ratio = ℓ₁ := by
      dsimp [ratio]; rw [hEqSq, Nat.mul_div_cancel _ hℓ₁_pos]
    have hℓ₁_dvd : ℓ₁ ∣ L :=
      dvd_trans (levelSide_dvd_of_le s (by omega) jPrev.isLt) hdiv
    let c : Torus d (L / ℓ₁) := fun i => (((x i).val / ℓ₁ : ℕ) : ZMod (L / ℓ₁))
    have hc_val : ∀ i : Fin d, (c i).val = (x i).val / ℓ₁ := by
      intro i
      apply zmod_val_natCast_of_lt
      rw [Nat.div_lt_iff_lt_mul hℓ₁_pos, Nat.div_mul_cancel hℓ₁_dvd]
      exact zmod_val_lt (x i)
    let C : GridBlock d s k L := ⟨jPrev, c⟩
    rw [Finset.mem_biUnion]
    refine ⟨C, ?_, ?_⟩
    · unfold blockChildren
      rw [dif_pos hB, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, rfl, fun i => ?_⟩
      change (c i).val / ratio = (B.2 i).val
      rw [hc_val i, Nat.div_div_eq_div_mul, hratio_eq, ← hEqSq]
      simp only [blockSites, cubeSites, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hx i
    · simp only [blockSites, cubeSites, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      exact (hc_val i).symm

private lemma blockChildren_pairwiseDisjoint {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (B : GridBlock d s k L) :
    ((blockChildren B : Set (GridBlock d s k L))).PairwiseDisjoint blockSites := by
  intro C₁ hC₁ C₂ hC₂ hne
  unfold blockChildren at hC₁ hC₂
  split_ifs at hC₁ hC₂ with hB
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hC₁ hC₂
    have hj : C₁.1 = C₂.1 := hC₁.1.trans hC₂.1.symm
    rcases C₁ with ⟨j₁, c₁⟩
    rcases C₂ with ⟨j₂, c₂⟩
    dsimp only at hj
    subst hj
    have hc : c₁ ≠ c₂ := fun h => hne (congrArg _ h)
    exact cubeSites_disjoint_of_ne hc
  · simp at hC₁

private lemma card_inter_biUnion_of_pairwiseDisjoint {α β : Type*} [DecidableEq α] [DecidableEq β]
    (W : Finset α) (S : Finset β) (f : β → Finset α)
    (hdisj : (S : Set β).PairwiseDisjoint f) :
    (W ∩ S.biUnion f).card = ∑ b ∈ S, (W ∩ f b).card := by
  have h1 : W ∩ S.biUnion f = S.biUnion (fun b => W ∩ f b) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hxW, b, hb, hxf⟩
      exact ⟨b, hb, hxW, hxf⟩
    · rintro ⟨b, hb, hxW, hxf⟩
      exact ⟨hxW, b, hb, hxf⟩
  have h2 : (S : Set β).PairwiseDisjoint (fun b => W ∩ f b) := by
    intro b₁ hb₁ b₂ hb₂ hne
    exact (hdisj hb₁ hb₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
  rw [h1, Finset.card_biUnion h2]

private lemma cubesIn_biUnion_eq_blockSites {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hs : 0 < s) (hdiv : levelSide s k ∣ L) (hk : 0 < k)
    (B : GridBlock d s k L) :
    letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk⟩
    let cubesB := Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
      cubeSites L (levelSide s 1) q ⊆ blockSites B
    cubesB.biUnion (cubeSites L (levelSide s 1)) = blockSites B := by
  letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk⟩
  have hℓ1_pos : 0 < levelSide s 1 := levelSide_pos hs 1
  apply Finset.Subset.antisymm
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨q, hq, hxq⟩
    exact (Finset.mem_filter.mp hq).2 hxq
  · intro x hx
    have hs_dvd : levelSide s 1 ∣ L :=
      dvd_trans (levelSide_dvd_of_le s (le_refl 1) hk) hdiv
    let q : Torus d (L / levelSide s 1) :=
      fun i => (((x i).val / levelSide s 1 : ℕ) : ZMod (L / levelSide s 1))
    have hq_val : ∀ i : Fin d, (q i).val = (x i).val / levelSide s 1 := by
      intro i
      apply zmod_val_natCast_of_lt
      rw [Nat.div_lt_iff_lt_mul hℓ1_pos, Nat.div_mul_cancel hs_dvd]
      exact zmod_val_lt (x i)
    have hxq : x ∈ cubeSites L (levelSide s 1) q := by
      simp only [cubeSites, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i; exact (hq_val i).symm
    have hsub : cubeSites L (levelSide s 1) q ⊆ blockSites B := by
      let B0 : GridBlock d s k L := ⟨⟨0, hk⟩, q⟩
      have hle0 : B0.1.val ≤ B.1.val := Nat.zero_le B.1.val
      rcases blockSites_nested_or_disjoint (B₁ := B0) (B₂ := B) hs hle0 with
        hsub' | hdisj
      · exact hsub'
      · exfalso
        exact Finset.disjoint_left.mp hdisj hxq hx
    rw [Finset.mem_biUnion]
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩, hxq⟩

private lemma levelThresh_mono {b : ℝ} (hb0 : 0 < b) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    levelThresh b i ≤ levelThresh b j := by
  unfold levelThresh
  have h1 : 1 - (i : ℤ) = -(((i - 1 : ℕ) : ℤ)) := by omega
  have h2 : 1 - (j : ℤ) = -(((j - 1 : ℕ) : ℤ)) := by omega
  rw [h1, h2, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  have hpow : (2 : ℝ) ^ (i - 1) ≤ (2 : ℝ) ^ (j - 1) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (i - 1) := by positivity
  have hinv : ((2 : ℝ) ^ (j - 1))⁻¹ ≤ ((2 : ℝ) ^ (i - 1))⁻¹ :=
    inv_anti₀ hpos hpow
  nlinarith

private lemma levelThresh_sub_pred {b : ℝ} {j : ℕ} (hj : 2 ≤ j) :
    levelThresh b j - levelThresh b (j - 1) = levelGap b j := by
  unfold levelThresh levelGap
  rw [if_neg (by omega : ¬ j ≤ 1)]
  have h1 : 1 - (j : ℤ) = -(((j - 1 : ℕ) : ℤ)) := by omega
  have h2 : 1 - ((j - 1 : ℕ) : ℤ) = -(((j - 2 : ℕ) : ℤ)) := by omega
  rw [h1, h2, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  have hj1 : j - 1 = (j - 2) + 1 := by omega
  rw [hj1, pow_succ]
  ring

private lemma blockLabelOf_e_le {d s k L : ℕ} [NeZero L]
    {b : ℝ} {W : Finset (Torus d L)} {B : GridBlock d s k L}
    (h : blockLabelOf b W B = .e) :
    ((W ∩ blockSites B).card : ℝ) / ((blockSites B).card : ℝ) ≤
      levelThresh b (B.1.val + 1) := by
  by_contra hnot; push_neg at hnot
  unfold blockLabelOf at h; dsimp only at h
  rw [if_neg (not_le.mpr hnot)] at h
  split_ifs at h

private lemma blockLabelOf_h_ge {d s k L : ℕ} [NeZero L]
    {b : ℝ} {W : Finset (Torus d L)} {B : GridBlock d s k L}
    (h : blockLabelOf b W B = .h) :
    1 - levelThresh b (B.1.val + 1) ≤
      ((W ∩ blockSites B).card : ℝ) / ((blockSites B).card : ℝ) := by
  unfold blockLabelOf at h; dsimp only at h
  split_ifs at h with h1 h2
  exact h2

/-- Downward induction density bound on `E`-cubes and `H`-cubes inside any read block `B`
    with respect to a `ParentClosed` read set `rd` satisfying `no_r2` below `B`:
    if `B ∈ rd`, `t = B.1.val`, and every non-deep read block strictly or weakly inside `B`
    has all its children in `rd`, then the total heavy occupancy in `E`-cubes of `B` is at most
    `b_{max 1 t} * |E-sites|`, and in `H`-cubes of `B` is at least
    `(1 - b_{max 1 t}) * |H-sites|`. -/
private lemma read_block_EH_density_bounds {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hs : 0 < s) (hdiv : levelSide s k ∣ L) (hk : 0 < k)
    {b : ℝ} (hb0 : 0 < b) (W : Finset (Torus d L))
    {rd : Finset (GridBlock d s k L)} (hPC : ParentClosed rd)
    (B : GridBlock d s k L) (hB_in : B ∈ rd)
    (hclosed : ∀ B' ∈ rd, blockSites B' ⊆ blockSites B →
      0 < B'.1.val → ¬ isDeepBlock rd (blockLabelOf b W) B' →
      ∀ C ∈ blockChildren B', C ∈ rd) :
    letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk⟩
    letI : DecidablePred (isDeepBlock rd (blockLabelOf b W)) := Classical.decPred _
    let cubesE := Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
      cubeSites L (levelSide s 1) q ⊆ blockSites B ∧
        cubeKindOf hk rd (blockLabelOf b W) q = .e
    let cubesH := Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
      cubeSites L (levelSide s 1) q ⊆ blockSites B ∧
        cubeKindOf hk rd (blockLabelOf b W) q = .h
    let b_sub := if B.1.val = 0 then levelThresh b 1
      else if isDeepBlock rd (blockLabelOf b W) B then levelThresh b (B.1.val + 1)
      else levelThresh b B.1.val
    (∑ q ∈ cubesE, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ) ≤
      b_sub * ((cubesE.card * s ^ d : ℕ) : ℝ)) ∧
    ((1 - b_sub) * ((cubesH.card * s ^ d : ℕ) : ℝ) ≤
      ∑ q ∈ cubesH, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) := by
  letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk⟩
  set lbl := blockLabelOf b W
  set kind := cubeKindOf hk rd lbl
  letI : DecidablePred (isDeepBlock rd lbl) := Classical.decPred (isDeepBlock rd lbl)
  have hℓ1_pos : 0 < levelSide s 1 := levelSide_pos hs 1
  have hs_dvd : levelSide s 1 ∣ L :=
    dvd_trans (levelSide_dvd_of_le s (le_refl 1) hk) hdiv
  have hcube_card : ∀ q : Torus d (L / levelSide s 1),
      (cubeSites L (levelSide s 1) q).card = s ^ d := by
    intro q
    have hc := cubeSites_card hℓ1_pos hs_dvd q
    simpa [levelSide] using hc
  suffices hmain : ∀ (n : ℕ) (B : GridBlock d s k L), B.1.val = n → B ∈ rd →
      (∀ B' ∈ rd, blockSites B' ⊆ blockSites B →
        0 < B'.1.val → ¬ isDeepBlock rd lbl B' →
        ∀ C ∈ blockChildren B', C ∈ rd) →
      let cubesE := Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
        cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ kind q = .e
      let cubesH := Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
        cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ kind q = .h
      let b_sub := if B.1.val = 0 then levelThresh b 1
        else if isDeepBlock rd lbl B then levelThresh b (B.1.val + 1)
        else levelThresh b B.1.val
      (∑ q ∈ cubesE, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ) ≤
        b_sub * ((cubesE.card * s ^ d : ℕ) : ℝ)) ∧
      ((1 - b_sub) * ((cubesH.card * s ^ d : ℕ) : ℝ) ≤
        ∑ q ∈ cubesH, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) by
    convert hmain B.1.val B rfl hB_in hclosed
  intro n
  induction n with
  | zero =>
    intro B hBn hB_in _
    dsimp only
    rw [if_pos hBn]
    rcases B with ⟨⟨jval, hjlt⟩, q₀⟩
    dsimp only at hBn
    subst hBn
    have hB0_in : (⟨⟨0, hk⟩, q₀⟩ : GridBlock d s k L) ∈ rd := hB_in
    have hkind_q₀ : kind q₀ = lbl ⟨⟨0, hk⟩, q₀⟩ := by
      dsimp [kind, cubeKindOf]
      rw [if_pos hB0_in]
    have hsub_iff : ∀ q : Torus d (L / levelSide s 1),
        cubeSites L (levelSide s 1) q ⊆ blockSites (⟨⟨0, hjlt⟩, q₀⟩ : GridBlock d s k L) ↔
          q = q₀ := by
      intro q
      refine ⟨fun hsub => ?_, fun h => h ▸ Finset.Subset.refl _⟩
      by_contra hne
      have hdisj := cubeSites_disjoint_of_ne (L := L) (ℓ := levelSide s 1) hne
      rcases cubeSites_nonempty hℓ1_pos hs_dvd q with ⟨x, hx⟩
      exact Finset.disjoint_left.mp hdisj hx (hsub hx)
    have hcard_pos : (0 : ℝ) < ((s ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos hs
    have hcard_q₀ : ((blockSites (⟨⟨0, hk⟩, q₀⟩ : GridBlock d s k L)).card : ℝ) =
        ((s ^ d : ℕ) : ℝ) := by
      unfold blockSites; exact_mod_cast hcube_card q₀
    constructor
    · by_cases he : kind q₀ = .e
      · have hEqE : (Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
            cubeSites L (levelSide s 1) q ⊆ blockSites (⟨⟨0, hjlt⟩, q₀⟩ : GridBlock d s k L) ∧
              kind q = .e) = {q₀} := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsub_iff,
            Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, h ▸ he⟩⟩
        rw [hEqE, Finset.sum_singleton, Finset.card_singleton, one_mul]
        have hlbl_e : blockLabelOf b W (⟨⟨0, hk⟩, q₀⟩ : GridBlock d s k L) = .e :=
          hkind_q₀.symm.trans he
        have hu := blockLabelOf_e_le hlbl_e
        rw [hcard_q₀] at hu
        exact (div_le_iff₀ hcard_pos).mp hu
      · have hEqE : (Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
            cubeSites L (levelSide s 1) q ⊆ blockSites (⟨⟨0, hjlt⟩, q₀⟩ : GridBlock d s k L) ∧
              kind q = .e) = ∅ := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsub_iff,
            Finset.notMem_empty, iff_false, not_and]
          intro hq; subst hq; exact he
        rw [hEqE]; simp
    · by_cases hh : kind q₀ = .h
      · have hEqH : (Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
            cubeSites L (levelSide s 1) q ⊆ blockSites (⟨⟨0, hjlt⟩, q₀⟩ : GridBlock d s k L) ∧
              kind q = .h) = {q₀} := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsub_iff,
            Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hh⟩⟩
        rw [hEqH, Finset.sum_singleton, Finset.card_singleton, one_mul]
        have hlbl_h : blockLabelOf b W (⟨⟨0, hk⟩, q₀⟩ : GridBlock d s k L) = .h :=
          hkind_q₀.symm.trans hh
        have hu := blockLabelOf_h_ge hlbl_h
        rw [hcard_q₀] at hu
        exact (le_div_iff₀ hcard_pos).mp hu
      · have hEqH : (Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
            cubeSites L (levelSide s 1) q ⊆ blockSites (⟨⟨0, hjlt⟩, q₀⟩ : GridBlock d s k L) ∧
              kind q = .h) = ∅ := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsub_iff,
            Finset.notMem_empty, iff_false, not_and]
          intro hq; subst hq; exact hh
        rw [hEqH]; simp
  | succ n ih =>
    intro B hBn hB_in hclosed
    have hpos : 0 < B.1.val := by omega
    have hne0 : B.1.val ≠ 0 := by omega
    dsimp only
    rw [if_neg hne0]
    by_cases hdeep : isDeepBlock rd lbl B
    · rw [if_pos hdeep]
      let cubesB := Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
        cubeSites L (levelSide s 1) q ⊆ blockSites B
      have hall_kind : ∀ q ∈ cubesB, kind q = lbl B := by
        intro q hq
        exact cubeKindOf_eq_of_deep_of_parentClosed hs hdiv hk hPC hdeep
          (Finset.mem_filter.mp hq).2
      have hdisj_cubes : (cubesB : Set (Torus d (L / levelSide s 1))).PairwiseDisjoint
          (cubeSites L (levelSide s 1)) := by
        intro q₁ _ q₂ _ hne; exact cubeSites_disjoint_of_ne hne
      have hbiU : cubesB.biUnion (cubeSites L (levelSide s 1)) = blockSites B :=
        cubesIn_biUnion_eq_blockSites hs hdiv hk B
      have hsum_W : ∑ q ∈ cubesB, (W ∩ cubeSites L (levelSide s 1) q).card =
          (W ∩ blockSites B).card := by
        rw [← card_inter_biUnion_of_pairwiseDisjoint W cubesB _ hdisj_cubes, hbiU]
      have hcard_B : (blockSites B).card = cubesB.card * s ^ d := by
        rw [← hbiU, Finset.card_biUnion hdisj_cubes]
        simp [hcube_card]
      have hcard_B_pos : (0 : ℝ) < ((blockSites B).card : ℝ) := by
        have hℓ_pos : 0 < levelSide s (B.1.val + 1) := levelSide_pos hs _
        have hℓ_dvd : levelSide s (B.1.val + 1) ∣ L :=
          dvd_trans (levelSide_dvd_of_le s (by omega) B.1.isLt) hdiv
        unfold blockSites
        rw [cubeSites_card hℓ_pos hℓ_dvd B.2]
        exact_mod_cast Nat.pow_pos hℓ_pos
      rcases hdeep.2.2.1 with he | hh
      · have hEqE : (Finset.univ.filter fun q =>
            cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ kind q = .e) = cubesB := by
          ext q; simp only [cubesB, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
          rw [hall_kind q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), he]
        have hEqH : (Finset.univ.filter fun q =>
            cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ kind q = .h) = ∅ := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro hsub
          rw [hall_kind q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩), he]
          decide
        rw [hEqE, hEqH]
        refine ⟨?_, by simp⟩
        have hsumR : (∑ q ∈ cubesB, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) =
            ((W ∩ blockSites B).card : ℝ) := by exact_mod_cast hsum_W
        rw [hsumR, ← hcard_B]
        exact (div_le_iff₀ hcard_B_pos).mp (blockLabelOf_e_le he)
      · have hEqH : (Finset.univ.filter fun q =>
            cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ kind q = .h) = cubesB := by
          ext q; simp only [cubesB, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
          rw [hall_kind q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), hh]
        have hEqE : (Finset.univ.filter fun q =>
            cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ kind q = .e) = ∅ := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro hsub
          rw [hall_kind q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩), hh]
          decide
        rw [hEqE, hEqH]
        refine ⟨by simp, ?_⟩
        have hsumR : (∑ q ∈ cubesB, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) =
            ((W ∩ blockSites B).card : ℝ) := by exact_mod_cast hsum_W
        rw [hsumR, ← hcard_B]
        exact (le_div_iff₀ hcard_B_pos).mp (blockLabelOf_h_ge hh)
    · rw [if_neg hdeep]
      have hall_ch_in : ∀ C ∈ blockChildren B, C ∈ rd :=
        hclosed B hB_in (Finset.Subset.refl _) hpos hdeep
      have hC_lvl : ∀ C ∈ blockChildren B, C.1.val = n := by
        intro C hC
        unfold blockChildren at hC
        rw [dif_pos hpos, Finset.mem_filter] at hC
        rcases hC.2 with ⟨hEq, _⟩
        have hv := congrArg Fin.val hEq
        dsimp only at hv
        omega
      let cubesE_of (X : GridBlock d s k L) :=
        Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
          cubeSites L (levelSide s 1) q ⊆ blockSites X ∧ kind q = .e
      let cubesH_of (X : GridBlock d s k L) :=
        Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
          cubeSites L (levelSide s 1) q ⊆ blockSites X ∧ kind q = .h
      have hpart_lbl : ∀ ( target : BlockLabel ),
          (Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
            cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ kind q = target) =
          (blockChildren B).biUnion (fun C =>
            Finset.univ.filter fun q =>
              cubeSites L (levelSide s 1) q ⊆ blockSites C ∧ kind q = target) ∧
          ((blockChildren B : Set (GridBlock d s k L))).PairwiseDisjoint (fun C =>
            Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
              cubeSites L (levelSide s 1) q ⊆ blockSites C ∧ kind q = target) := by
        intro target
        constructor
        · ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          constructor
          · rintro ⟨hqB, hk_eq⟩
            rcases cubeSites_nonempty hℓ1_pos hs_dvd q with ⟨x, hxq⟩
            have hxB : x ∈ (blockChildren B).biUnion blockSites := by
              rw [blockChildren_biUnion_blockSites hs hdiv B hpos]
              exact hqB hxq
            rcases Finset.mem_biUnion.mp hxB with ⟨C, hC, hxC⟩
            refine ⟨C, hC, ?_, hk_eq⟩
            let B0 : GridBlock d s k L := ⟨⟨0, hk⟩, q⟩
            have hle0 : B0.1.val ≤ C.1.val := Nat.zero_le C.1.val
            rcases blockSites_nested_or_disjoint (B₁ := B0) (B₂ := C) hs hle0 with
              hsub' | hdisj
            · exact hsub'
            · exfalso; exact Finset.disjoint_left.mp hdisj hxq hxC
          · rintro ⟨C, hC, hqC, hk_eq⟩
            exact ⟨Finset.Subset.trans hqC (blockSites_subset_of_mem_blockChildren hs hC), hk_eq⟩
        · intro C₁ hC₁ C₂ hC₂ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro q hq₁ hq₂
          rcases cubeSites_nonempty hℓ1_pos hs_dvd q with ⟨x, hxq⟩
          have hdisjC := blockChildren_pairwiseDisjoint B hC₁ hC₂ hne
          exact Finset.disjoint_left.mp hdisjC
            ((Finset.mem_filter.mp hq₁).2.1 hxq) ((Finset.mem_filter.mp hq₂).2.1 hxq)
      have hb_le : ∀ C ∈ blockChildren B,
          (if C.1.val = 0 then levelThresh b 1
            else if isDeepBlock rd lbl C then levelThresh b (C.1.val + 1)
            else levelThresh b C.1.val) ≤ levelThresh b B.1.val := by
        intro C hC
        have hCn : C.1.val = n := hC_lvl C hC
        split_ifs with h0 hdC
        · rw [hBn]; exact levelThresh_mono hb0 (le_refl 1) (by omega)
        · rw [hCn, hBn]
        · rw [hCn, hBn]; exact levelThresh_mono hb0 (by omega) (by omega)
      have hC_ih : ∀ C ∈ blockChildren B,
          (∑ q ∈ cubesE_of C, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ) ≤
            levelThresh b B.1.val * (((cubesE_of C).card * s ^ d : ℕ) : ℝ)) ∧
          ((1 - levelThresh b B.1.val) * (((cubesH_of C).card * s ^ d : ℕ) : ℝ) ≤
            ∑ q ∈ cubesH_of C, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) := by
        intro C hC
        have hclosedC : ∀ B' ∈ rd, blockSites B' ⊆ blockSites C →
            0 < B'.1.val → ¬ isDeepBlock rd lbl B' → ∀ C' ∈ blockChildren B', C' ∈ rd := by
          intro B' hB' hsub'
          exact hclosed B' hB' (Finset.Subset.trans hsub'
            (blockSites_subset_of_mem_blockChildren hs hC))
        obtain ⟨ihE, ihH⟩ := ih C (hC_lvl C hC) (hall_ch_in C hC) hclosedC
        have hble := hb_le C hC
        refine ⟨le_trans ihE ?_, le_trans ?_ ihH⟩
        · exact mul_le_mul_of_nonneg_right hble (by positivity)
        · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      obtain ⟨hEqE, hDisjE⟩ := hpart_lbl .e
      obtain ⟨hEqH, hDisjH⟩ := hpart_lbl .h
      change (∑ q ∈ cubesE_of B, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ) ≤
          levelThresh b B.1.val * (((cubesE_of B).card * s ^ d : ℕ) : ℝ)) ∧
        ((1 - levelThresh b B.1.val) * (((cubesH_of B).card * s ^ d : ℕ) : ℝ) ≤
          ∑ q ∈ cubesH_of B, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ))
      constructor
      · have hcardE : (cubesE_of B).card = ∑ C ∈ blockChildren B, (cubesE_of C).card := by
          change (Finset.univ.filter fun q =>
            cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ kind q = .e).card = _
          rw [hEqE, Finset.card_biUnion hDisjE]
        have hsumE : (∑ q ∈ cubesE_of B, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) =
            ∑ C ∈ blockChildren B, ∑ q ∈ cubesE_of C,
              ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ) := by
          change (∑ q ∈ Finset.univ.filter fun q =>
            cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ kind q = .e, _) = _
          rw [hEqE, Finset.sum_biUnion hDisjE]
        rw [hsumE, hcardE]
        calc ∑ C ∈ blockChildren B, ∑ q ∈ cubesE_of C,
              ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)
            ≤ ∑ C ∈ blockChildren B,
                levelThresh b B.1.val * (((cubesE_of C).card * s ^ d : ℕ) : ℝ) :=
              Finset.sum_le_sum fun C hC => (hC_ih C hC).1
          _ = levelThresh b B.1.val *
                (((∑ C ∈ blockChildren B, (cubesE_of C).card) * s ^ d : ℕ) : ℝ) := by
              push_cast
              rw [← Finset.mul_sum, Finset.sum_mul]
      · have hcardH : (cubesH_of B).card = ∑ C ∈ blockChildren B, (cubesH_of C).card := by
          change (Finset.univ.filter fun q =>
            cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ kind q = .h).card = _
          rw [hEqH, Finset.card_biUnion hDisjH]
        have hsumH : (∑ q ∈ cubesH_of B, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) =
            ∑ C ∈ blockChildren B, ∑ q ∈ cubesH_of C,
              ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ) := by
          change (∑ q ∈ Finset.univ.filter fun q =>
            cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ kind q = .h, _) = _
          rw [hEqH, Finset.sum_biUnion hDisjH]
        rw [hsumH, hcardH]
        calc (1 - levelThresh b B.1.val) *
              (((∑ C ∈ blockChildren B, (cubesH_of C).card) * s ^ d : ℕ) : ℝ)
            = ∑ C ∈ blockChildren B,
                (1 - levelThresh b B.1.val) * (((cubesH_of C).card * s ^ d : ℕ) : ℝ) := by
              push_cast
              rw [← Finset.mul_sum, Finset.sum_mul]
          _ ≤ ∑ C ∈ blockChildren B, ∑ q ∈ cubesH_of C,
                ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ) :=
              Finset.sum_le_sum fun C hC => (hC_ih C hC).2

/-- Equation (5.1): in the final leaf, any read block `B` of label `e` has at least one cube
    in `B` whose kind is NOT `H`, and any read block `B` of label `h` has at least one cube
    in `B` whose kind is NOT `E`. -/
private lemma eq_5_1_not_all_opposite {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hd : 1 ≤ d) (hs1 : 1 < s) (hdiv : levelSide s k ∣ L) (hk : 0 < k)
    {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1 / 16) (M : ℕ) (W : Finset (Torus d L))
    (B : GridBlock d s k L) (hB_in : B ∈ runReading hk M (blockLabelOf b W)) :
    letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk⟩
    let kind := cubeKindOf hk (runReading hk M (blockLabelOf b W)) (blockLabelOf b W)
    (blockLabelOf b W B = .e →
      ∃ q : Torus d (L / levelSide s 1),
        cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ kind q ≠ .h) ∧
    (blockLabelOf b W B = .h →
      ∃ q : Torus d (L / levelSide s 1),
        cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ kind q ≠ .e) := by
  letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk⟩
  have hs : 0 < s := by omega
  set lbl := blockLabelOf b W
  set rd := runReading hk M lbl
  set kind := cubeKindOf hk rd lbl
  have hPC : ParentClosed rd := parentClosed_runReading hd hs1 hdiv hk M lbl
  have hclosed : ∀ B' ∈ rd, blockSites B' ⊆ blockSites B →
      0 < B'.1.val → ¬ isDeepBlock rd lbl B' → ∀ C ∈ blockChildren B', C ∈ rd := by
    intro B' hB' _ hpos hndeep
    exact runReading_no_r2 hk M lbl hB' hpos hndeep
  letI : DecidablePred (isDeepBlock rd lbl) := Classical.decPred _
  obtain ⟨hE_bound, hH_bound⟩ :=
    read_block_EH_density_bounds hs hdiv hk hb0 W hPC B hB_in hclosed
  let cubesB := Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
    cubeSites L (levelSide s 1) q ⊆ blockSites B
  have hℓ1_pos : 0 < levelSide s 1 := levelSide_pos hs 1
  have hs_dvd : levelSide s 1 ∣ L :=
    dvd_trans (levelSide_dvd_of_le s (le_refl 1) hk) hdiv
  have hcube_card : ∀ q : Torus d (L / levelSide s 1),
      (cubeSites L (levelSide s 1) q).card = s ^ d := by
    intro q; simpa [levelSide] using cubeSites_card hℓ1_pos hs_dvd q
  have hdisj_cubes : (cubesB : Set (Torus d (L / levelSide s 1))).PairwiseDisjoint
      (cubeSites L (levelSide s 1)) := fun _ _ _ _ hne => cubeSites_disjoint_of_ne hne
  have hbiU : cubesB.biUnion (cubeSites L (levelSide s 1)) = blockSites B :=
    cubesIn_biUnion_eq_blockSites hs hdiv hk B
  have hsum_W : (∑ q ∈ cubesB, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) =
      ((W ∩ blockSites B).card : ℝ) := by
    have hnat : ∑ q ∈ cubesB, (W ∩ cubeSites L (levelSide s 1) q).card =
        (W ∩ blockSites B).card := by
      rw [← card_inter_biUnion_of_pairwiseDisjoint W cubesB _ hdisj_cubes, hbiU]
    exact_mod_cast hnat
  have hcard_B : (blockSites B).card = cubesB.card * s ^ d := by
    rw [← hbiU, Finset.card_biUnion hdisj_cubes]; simp [hcube_card]
  have hℓ_pos : 0 < levelSide s (B.1.val + 1) := levelSide_pos hs _
  have hℓ_dvd : levelSide s (B.1.val + 1) ∣ L :=
    dvd_trans (levelSide_dvd_of_le s (by omega) B.1.isLt) hdiv
  have hcard_B_pos : (0 : ℝ) < ((blockSites B).card : ℝ) := by
    unfold blockSites; rw [cubeSites_card hℓ_pos hℓ_dvd B.2]
    exact_mod_cast Nat.pow_pos hℓ_pos
  have hb_sub_le : (if B.1.val = 0 then levelThresh b 1
      else if isDeepBlock rd lbl B then levelThresh b (B.1.val + 1)
      else levelThresh b B.1.val) ≤ 2 * b := by
    split_ifs with h0 hdB
    · exact (levelThresh_bounds hb0 hb1 (le_refl 1)).2.1
    · exact (levelThresh_bounds hb0 hb1 (by omega)).2.1
    · exact (levelThresh_bounds hb0 hb1 (by omega)).2.1
  obtain ⟨_, hbj_le, _⟩ := levelThresh_bounds hb0 hb1 (by omega : 1 ≤ B.1.val + 1)
  constructor
  · intro he
    by_contra hallH
    push_neg at hallH
    have hEqH : (Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
        cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ kind q = .h) = cubesB := by
      ext q; simp only [cubesB, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.1, fun h => ⟨h, hallH q h⟩⟩
    rw [hEqH, hsum_W, ← hcard_B] at hH_bound
    have hW_le : ((W ∩ blockSites B).card : ℝ) ≤ 2 * b * ((blockSites B).card : ℝ) := by
      have h1 := (div_le_iff₀ hcard_B_pos).mp (blockLabelOf_e_le he)
      nlinarith
    have hW_ge : (1 - 2 * b) * ((blockSites B).card : ℝ) ≤ ((W ∩ blockSites B).card : ℝ) := by
      nlinarith
    nlinarith
  · intro hh
    by_contra hallE
    push_neg at hallE
    have hEqE : (Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
        cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ kind q = .e) = cubesB := by
      ext q; simp only [cubesB, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.1, fun h => ⟨h, hallE q h⟩⟩
    rw [hEqE, hsum_W, ← hcard_B] at hE_bound
    have hW_ge : (1 - 2 * b) * ((blockSites B).card : ℝ) ≤ ((W ∩ blockSites B).card : ℝ) := by
      have h1 := (le_div_iff₀ hcard_B_pos).mp (blockLabelOf_h_ge hh)
      nlinarith
    have hW_le : ((W ∩ blockSites B).card : ℝ) ≤ 2 * b * ((blockSites B).card : ℝ) := by
      nlinarith
    nlinarith

private def subcubeEmb {d M_grid m : ℕ} (base : Fin d → ℕ) (r : Fin d → Fin m) :
    Torus d M_grid :=
  fun i => (((base i + (r i).val : ℕ) : ZMod M_grid))

private lemma subcubeEmb_inj {d M_grid m : ℕ} [NeZero M_grid]
    (hm : m ≤ M_grid) (base : Fin d → ℕ) (r₁ r₂ : Fin d → Fin m)
    (hEq : subcubeEmb (M_grid := M_grid) base r₁ = subcubeEmb (M_grid := M_grid) base r₂) :
    r₁ = r₂ := by
  funext i
  have hi : (((base i : ZMod M_grid) + ((r₁ i).val : ZMod M_grid))) =
      ((base i : ZMod M_grid) + ((r₂ i).val : ZMod M_grid)) := by
    have h := congrArg (fun x : Torus d M_grid => x i) hEq
    simpa [subcubeEmb, Nat.cast_add] using h
  have hcancel : (((r₁ i).val : ZMod M_grid)) = (((r₂ i).val : ZMod M_grid)) :=
    add_left_cancel hi
  have hv := congrArg ZMod.val hcancel
  rw [zmod_val_natCast_of_lt (lt_of_lt_of_le (r₁ i).isLt hm),
    zmod_val_natCast_of_lt (lt_of_lt_of_le (r₂ i).isLt hm)] at hv
  exact Fin.ext hv

private lemma subcubeEmb_gridNeighbor_of_cubeAdj {d M_grid m : ℕ} [NeZero M_grid]
    (hm : m ≤ M_grid) (base : Fin d → ℕ) {r₁ r₂ : Fin d → Fin m}
    (hadj : cubeAdj r₁ r₂) :
    gridNeighbor (subcubeEmb (M_grid := M_grid) base r₁)
      (subcubeEmb (M_grid := M_grid) base r₂) := by
  rcases hadj with ⟨j, hother, hstep⟩
  refine ⟨?_, fun i => ?_⟩
  · intro hEq
    have hr := subcubeEmb_inj hm base r₁ r₂ hEq
    subst hr
    omega
  · by_cases hij : i = j
    · subst hij
      rcases hstep with hplus | hminus
      · right; left
        dsimp [subcubeEmb]
        rw [← hplus]
        have h1 : base i + ((r₁ i).val + 1) = (base i + (r₁ i).val) + 1 := by omega
        rw [h1, Nat.cast_add, Nat.cast_one]
      · right; right
        dsimp [subcubeEmb]
        rw [← hminus]
        have h1 : base i + ((r₂ i).val + 1) = (base i + (r₂ i).val) + 1 := by omega
        rw [h1, Nat.cast_add, Nat.cast_one]
    · left
      dsimp [subcubeEmb]
      rw [hother i hij]

private lemma card_cubeAdj_neighbors_le {d m : ℕ} (y : Fin d → Fin m) :
    (Finset.univ.filter fun x : Fin d → Fin m => cubeAdj x y).card ≤ 2 * d := by
  let f : Fin d × Bool → Fin d → Fin m := fun p i =>
    if i = p.1 then
      if p.2 then
        if h : (y i).val + 1 < m then ⟨(y i).val + 1, h⟩ else y i
      else
        if h : 0 < (y i).val then ⟨(y i).val - 1, lt_trans (Nat.sub_lt h Nat.zero_lt_one) (y i).isLt⟩
        else y i
    else y i
  have hsub : (Finset.univ.filter fun x : Fin d → Fin m => cubeAdj x y) ⊆
      (Finset.univ : Finset (Fin d × Bool)).image f := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨j, hother, hstep⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rcases hstep with h1 | h2
    · refine ⟨(j, false), ?_⟩
      funext i
      dsimp only [f]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        have hpos : 0 < (y i).val := by omega
        change (if h : 0 < (y i).val then
          (⟨(y i).val - 1, lt_trans (Nat.sub_lt h Nat.zero_lt_one) (y i).isLt⟩ : Fin m)
          else y i) = x i
        rw [dif_pos hpos]
        ext; dsimp; omega
      · rw [if_neg hij, hother i hij]
    · refine ⟨(j, true), ?_⟩
      funext i
      dsimp only [f]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        have hlt : (y i).val + 1 < m := by rw [h2]; exact (x i).isLt
        change (if h : (y i).val + 1 < m then (⟨(y i).val + 1, h⟩ : Fin m) else y i) = x i
        rw [dif_pos hlt]
        ext; dsimp; omega
      · rw [if_neg hij, hother i hij]
  calc (Finset.univ.filter fun x : Fin d → Fin m => cubeAdj x y).card
      ≤ ((Finset.univ : Finset (Fin d × Bool)).image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin d × Bool)).card := Finset.card_image_le
    _ = 2 * d := by simp [Nat.mul_comm]

private lemma rpow_sub_one_div_bound {d : ℕ} (hd : 2 ≤ d)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    α * ((m ^ (d - 1) : ℕ) : ℝ) ≤
      (α * ((m ^ d : ℕ) : ℝ)) ^ (((d : ℝ) - 1) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hexp_nonneg : 0 ≤ ((d : ℝ) - 1) / (d : ℝ) := by
    apply div_nonneg _ (le_of_lt hd_pos)
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    linarith
  have hexp_le1 : ((d : ℝ) - 1) / (d : ℝ) ≤ 1 := by
    rw [div_le_one hd_pos]; linarith
  have hα_pow : α ≤ α ^ (((d : ℝ) - 1) / (d : ℝ)) := by
    rcases eq_or_lt_of_le hα0 with rfl | hα_pos
    · have hexp_ne0 : ((d : ℝ) - 1) / (d : ℝ) ≠ 0 := by
        apply div_ne_zero _ (ne_of_gt hd_pos)
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      rw [Real.zero_rpow hexp_ne0]
    · calc α = α ^ (1 : ℝ) := (Real.rpow_one α).symm
        _ ≤ α ^ (((d : ℝ) - 1) / (d : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hα_pos hα1 hexp_le1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_pow : (((m ^ d : ℕ) : ℝ)) ^ (((d : ℝ) - 1) / (d : ℝ)) = ((m ^ (d - 1) : ℕ) : ℝ) := by
    push_cast
    rw [← Real.rpow_natCast (m : ℝ) d, ← Real.rpow_mul (le_of_lt hm_pos)]
    have hmul : (d : ℝ) * (((d : ℝ) - 1) / (d : ℝ)) = ((d - 1 : ℕ) : ℝ) := by
      rw [mul_div_cancel₀ _ (ne_of_gt hd_pos), Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [hmul, Real.rpow_natCast]
  rw [Real.mul_rpow hα0 (by positivity), hm_pow]
  exact mul_le_mul_of_nonneg_right hα_pow (by positivity)

private lemma iso_pay_lower_bound {d s k L : ℕ} (hd : 2 ≤ d)
    [NeZero L] [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk0 : 0 < k) (lam : Leaf d s k L) (A : Finset (Torus d L))
    {c_iso : ℝ} (hc_iso : 0 < c_iso)
    (h_iso : ∀ (m : ℕ), 1 ≤ m → ∀ Eset : Finset (Fin d → Fin m),
      c_iso * ((min Eset.card (m ^ d - Eset.card) : ℕ) : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
        (((Finset.univ ×ˢ Finset.univ).filter fun p : (Fin d → Fin m) × (Fin d → Fin m) =>
          p.1 ∈ Eset ∧ p.2 ∉ Eset ∧ cubeAdj p.1 p.2).card : ℝ))
    (m : ℕ) (hm1 : 1 ≤ m) (hm_le : m ≤ L / levelSide s 1)
    (base : Fin d → ℕ)
    (hinA : ∀ r : Fin d → Fin m,
      cubeSites L (levelSide s 1) (subcubeEmb base r) ⊆ A)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hcase :
      let Eset := Finset.univ.filter fun r : Fin d → Fin m =>
        leafCubeKind hk0 lam (subcubeEmb base r) = .e
      let Nset := Finset.univ.filter fun r : Fin d → Fin m =>
        leafCubeKind hk0 lam (subcubeEmb base r) = .n
      (γ / 4) * ((m ^ (d - 1) : ℕ) : ℝ) ≤ (Nset.card : ℝ) ∨
        (γ / 2) * ((m ^ d : ℕ) : ℝ) ≤ ((min Eset.card (m ^ d - Eset.card) : ℕ) : ℝ)) :
    min (1 / 4 : ℝ) (c_iso / (4 * (d : ℝ))) * γ * ((m ^ (d - 1) : ℕ) : ℝ) ≤
      (payCountIn hk0 lam A : ℝ) := by
  letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
  set kind := leafCubeKind hk0 lam
  let emb : (Fin d → Fin m) → Torus d (L / levelSide s 1) := subcubeEmb base
  have hemb_inj : Function.Injective emb := subcubeEmb_inj hm_le base
  let Eset := Finset.univ.filter fun r : Fin d → Fin m => kind (emb r) = .e
  let Nset := Finset.univ.filter fun r : Fin d → Fin m => kind (emb r) = .n
  let c := min (1 / 4 : ℝ) (c_iso / (4 * (d : ℝ)))
  have hN_le_pay : Nset.card ≤ (Finset.univ.filter fun q =>
      cubeSites L (levelSide s 1) q ⊆ A ∧ kind q = .n).card := by
    have hsubN : Nset.image emb ⊆ Finset.univ.filter fun q =>
        cubeSites L (levelSide s 1) q ⊆ A ∧ kind q = .n := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinA r, (Finset.mem_filter.mp hr).2⟩
    rw [← Finset.card_image_of_injective Nset hemb_inj]
    exact Finset.card_le_card hsubN
  rcases hcase with hN_big | hE_bal
  · have hc_le : c ≤ 1 / 4 := min_le_left _ _
    have hpay_ge : (Nset.card : ℝ) ≤ (payCountIn hk0 lam A : ℝ) := by
      unfold payCountIn
      have hnat : Nset.card ≤ (Finset.univ.filter fun q =>
          cubeSites L (levelSide s 1) q ⊆ A ∧ kind q = .n).card +
        ((Finset.univ ×ˢ Finset.univ).filter fun p =>
          cubeSites L (levelSide s 1) p.1 ⊆ A ∧
          cubeSites L (levelSide s 1) p.2 ⊆ A ∧
          gridNeighbor p.1 p.2 ∧ kind p.1 = .e ∧ kind p.2 = .h).card :=
        le_trans hN_le_pay (Nat.le_add_right _ _)
      exact_mod_cast hnat
    calc c * γ * ((m ^ (d - 1) : ℕ) : ℝ)
        ≤ (1 / 4) * γ * ((m ^ (d - 1) : ℕ) : ℝ) := by
          gcongr
      _ = (γ / 4) * ((m ^ (d - 1) : ℕ) : ℝ) := by ring
      _ ≤ (Nset.card : ℝ) := hN_big
      _ ≤ (payCountIn hk0 lam A : ℝ) := hpay_ge
  · let bdry := (Finset.univ ×ˢ Finset.univ).filter
      fun p : (Fin d → Fin m) × (Fin d → Fin m) =>
        p.1 ∈ Eset ∧ p.2 ∉ Eset ∧ cubeAdj p.1 p.2
    let bdryH := bdry.filter fun p => kind (emb p.2) = .h
    let bdryN := bdry.filter fun p => kind (emb p.2) = .n
    have hbdry_sub : bdry ⊆ bdryH ∪ bdryN := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hp1, hp2, _⟩
      have hne_e : kind (emb p.2) ≠ .e := fun he =>
        hp2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      cases hk2 : kind (emb p.2) with
      | e => exact absurd hk2 hne_e
      | h => exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hk2⟩)
      | n => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hk2⟩)
    have hbdry_card : bdry.card ≤ bdryH.card + bdryN.card :=
      le_trans (Finset.card_le_card hbdry_sub) (Finset.card_union_le _ _)
    have hbdryN_le : bdryN.card ≤ (2 * d) * Nset.card := by
      have hsub_prod : bdryN ⊆ Nset.biUnion (fun r₂ =>
          (Finset.univ.filter fun r₁ => cubeAdj r₁ r₂).image (fun r₁ => (r₁, r₂))) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_b, hkn⟩
        rcases Finset.mem_filter.mp hp_b with ⟨_, _, _, hadj⟩
        rw [Finset.mem_biUnion]
        refine ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkn⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩,
          Prod.eta p⟩
      calc bdryN.card
          ≤ (Nset.biUnion (fun r₂ =>
              (Finset.univ.filter fun r₁ => cubeAdj r₁ r₂).image (fun r₁ => (r₁, r₂)))).card :=
            Finset.card_le_card hsub_prod
        _ ≤ ∑ r₂ ∈ Nset, ((Finset.univ.filter fun r₁ => cubeAdj r₁ r₂).image
              (fun r₁ => (r₁, r₂))).card := Finset.card_biUnion_le
        _ ≤ ∑ r₂ ∈ Nset, (Finset.univ.filter fun r₁ => cubeAdj r₁ r₂).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ ≤ ∑ _r₂ ∈ Nset, 2 * d :=
            Finset.sum_le_sum fun r₂ _ => card_cubeAdj_neighbors_le r₂
        _ = (2 * d) * Nset.card := by simp [Nat.mul_comm]
    have hbdryH_le_pay : bdryH.card ≤
        ((Finset.univ ×ˢ Finset.univ).filter fun p =>
          cubeSites L (levelSide s 1) p.1 ⊆ A ∧
          cubeSites L (levelSide s 1) p.2 ⊆ A ∧
          gridNeighbor p.1 p.2 ∧ kind p.1 = .e ∧ kind p.2 = .h).card := by
      let emb2 : (Fin d → Fin m) × (Fin d → Fin m) →
          Torus d (L / levelSide s 1) × Torus d (L / levelSide s 1) :=
        fun p => (emb p.1, emb p.2)
      have hemb2_inj : Function.Injective emb2 := by
        intro p₁ p₂ hEq
        exact Prod.ext (hemb_inj (congrArg Prod.fst hEq)) (hemb_inj (congrArg Prod.snd hEq))
      have hsubH : bdryH.image emb2 ⊆
          (Finset.univ ×ˢ Finset.univ).filter fun p =>
            cubeSites L (levelSide s 1) p.1 ⊆ A ∧
            cubeSites L (levelSide s 1) p.2 ⊆ A ∧
            gridNeighbor p.1 p.2 ∧ kind p.1 = .e ∧ kind p.2 = .h := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        rcases Finset.mem_filter.mp hp with ⟨hp_b, hkh⟩
        rcases Finset.mem_filter.mp hp_b with ⟨_, hp1, _, hadj⟩
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            hinA p.1, hinA p.2,
            subcubeEmb_gridNeighbor_of_cubeAdj hm_le base hadj,
            (Finset.mem_filter.mp hp1).2, hkh⟩
      rw [← Finset.card_image_of_injective bdryH hemb2_inj]
      exact Finset.card_le_card hsubH
    have hbdry_le_2d_pay : bdry.card ≤ (2 * d) * payCountIn hk0 lam A := by
      have hd1 : 1 ≤ 2 * d := by omega
      calc bdry.card
          ≤ bdryH.card + bdryN.card := hbdry_card
        _ ≤ bdryH.card + (2 * d) * Nset.card := Nat.add_le_add_left hbdryN_le _
        _ ≤ (2 * d) * bdryH.card + (2 * d) * Nset.card :=
            Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by omega)) _
        _ = (2 * d) * (Nset.card + bdryH.card) := by ring
        _ ≤ (2 * d) * payCountIn hk0 lam A :=
            Nat.mul_le_mul_left _ (Nat.add_le_add hN_le_pay hbdryH_le_pay)
    have hiso_step := h_iso m hm1 Eset
    have hexp_nonneg : 0 ≤ ((d : ℝ) - 1) / (d : ℝ) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      apply div_nonneg _ (le_of_lt hd_pos)
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      linarith
    have hrpow_mono : ((γ / 2) * ((m ^ d : ℕ) : ℝ)) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
        ((min Eset.card (m ^ d - Eset.card) : ℕ) : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hE_bal hexp_nonneg
    have hrpow_lb := rpow_sub_one_div_bound hd (α := γ / 2) (by positivity) (by linarith) m hm1
    have hbdry_R : c_iso * (γ / 2) * ((m ^ (d - 1) : ℕ) : ℝ) ≤ (bdry.card : ℝ) := by
      calc c_iso * (γ / 2) * ((m ^ (d - 1) : ℕ) : ℝ)
          = c_iso * ((γ / 2) * ((m ^ (d - 1) : ℕ) : ℝ)) := by ring
        _ ≤ c_iso * (((γ / 2) * ((m ^ d : ℕ) : ℝ)) ^ (((d : ℝ) - 1) / (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hrpow_lb (le_of_lt hc_iso)
        _ ≤ c_iso * (((min Eset.card (m ^ d - Eset.card) : ℕ) : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hrpow_mono (le_of_lt hc_iso)
        _ ≤ (bdry.card : ℝ) := hiso_step
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have h2d_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
    have hpay_R : (c_iso / (4 * (d : ℝ))) * γ * ((m ^ (d - 1) : ℕ) : ℝ) ≤
        (payCountIn hk0 lam A : ℝ) := by
      have hbdry_le_R : (bdry.card : ℝ) ≤ (2 * (d : ℝ)) * (payCountIn hk0 lam A : ℝ) := by
        exact_mod_cast hbdry_le_2d_pay
      have h1 : c_iso * (γ / 2) * ((m ^ (d - 1) : ℕ) : ℝ) ≤
          (payCountIn hk0 lam A : ℝ) * (2 * (d : ℝ)) := by
        linarith [le_trans hbdry_R hbdry_le_R]
      have h2 : (c_iso * (γ / 2) * ((m ^ (d - 1) : ℕ) : ℝ)) / (2 * (d : ℝ)) ≤
          (payCountIn hk0 lam A : ℝ) := (div_le_iff₀ h2d_pos).mpr h1
      have hEq : (c_iso * (γ / 2) * ((m ^ (d - 1) : ℕ) : ℝ)) / (2 * (d : ℝ)) =
          (c_iso / (4 * (d : ℝ))) * γ * ((m ^ (d - 1) : ℕ) : ℝ) := by
        field_simp
        ring
      rwa [hEq] at h2
    have hc_le2 : c ≤ c_iso / (4 * (d : ℝ)) := min_le_right _ _
    calc c * γ * ((m ^ (d - 1) : ℕ) : ℝ)
        ≤ (c_iso / (4 * (d : ℝ))) * γ * ((m ^ (d - 1) : ℕ) : ℝ) := by gcongr
      _ ≤ (payCountIn hk0 lam A : ℝ) := hpay_R

private lemma block_subcubeEmb_spec {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hs : 0 < s) (hdiv : levelSide s k ∣ L) (hk0 : 0 < k)
    (B : GridBlock d s k L) :
    letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
    let m := levelSide s (B.1.val + 1) / s
    let base : Fin d → ℕ := fun i => (B.2 i).val * m
    1 ≤ m ∧ m ≤ L / levelSide s 1 ∧
      (∀ r : Fin d → Fin m,
        cubeSites L (levelSide s 1) (subcubeEmb base r) ⊆ blockSites B) ∧
      (Finset.univ : Finset (Fin d → Fin m)).image (subcubeEmb base) =
        Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
          cubeSites L (levelSide s 1) q ⊆ blockSites B := by
  letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
  set ℓ := levelSide s (B.1.val + 1)
  set m := ℓ / s
  let base : Fin d → ℕ := fun i => (B.2 i).val * m
  have hℓ_pos : 0 < ℓ := levelSide_pos hs _
  have hs_eq : levelSide s 1 = s := rfl
  have hs_dvd_ℓ : s ∣ ℓ := by
    rw [← hs_eq]
    exact levelSide_dvd_of_le s (le_refl 1) (by omega)
  have hm_mul : m * s = ℓ := Nat.div_mul_cancel hs_dvd_ℓ
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, zero_mul] at hm_mul
      omega
    · exact hpos
  have hℓ_dvd_L : ℓ ∣ L := dvd_trans (levelSide_dvd_of_le s (by omega) B.1.isLt) hdiv
  have hdiv_eq : L / s = (L / ℓ) * m := by
    have hL : L = ((L / ℓ) * m) * s := by
      calc L = (L / ℓ) * ℓ := (Nat.div_mul_cancel hℓ_dvd_L).symm
        _ = (L / ℓ) * (m * s) := by rw [hm_mul]
        _ = ((L / ℓ) * m) * s := by ring
    conv_lhs => rw [hL]
    exact Nat.mul_div_cancel _ hs
  have hLℓ_pos : 0 < L / ℓ := Nat.pos_of_ne_zero (NeZero.ne (L / ℓ))
  have hm_le : m ≤ L / levelSide s 1 := by
    rw [hs_eq, hdiv_eq]
    exact Nat.le_mul_of_pos_left m hLℓ_pos
  have hemb_val : ∀ (r : Fin d → Fin m) (i : Fin d),
      (subcubeEmb (M_grid := L / levelSide s 1) base r i).val =
        (B.2 i).val * m + (r i).val := by
    intro r i
    apply zmod_val_natCast_of_lt
    rw [hs_eq, hdiv_eq]
    have hBi : (B.2 i).val + 1 ≤ L / ℓ := Nat.succ_le_of_lt (zmod_val_lt (B.2 i))
    calc (B.2 i).val * m + (r i).val
        < (B.2 i).val * m + m := Nat.add_lt_add_left (r i).isLt _
      _ = ((B.2 i).val + 1) * m := by ring
      _ ≤ (L / ℓ) * m := Nat.mul_le_mul_right m hBi
  have hsub : ∀ r : Fin d → Fin m,
      cubeSites L (levelSide s 1) (subcubeEmb base r) ⊆ blockSites B := by
    intro r x hx
    simp only [blockSites, cubeSites, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro i
    calc (x i).val / ℓ
        = (x i).val / (s * m) := by rw [← hm_mul, Nat.mul_comm]
      _ = ((x i).val / s) / m := (Nat.div_div_eq_div_mul _ _ _).symm
      _ = ((x i).val / levelSide s 1) / m := rfl
      _ = (subcubeEmb (M_grid := L / levelSide s 1) base r i).val / m := by rw [hx i]
      _ = ((B.2 i).val * m + (r i).val) / m := by rw [hemb_val r i]
      _ = (B.2 i).val := mul_add_div_of_lt (r i).isLt
  refine ⟨by omega, hm_le, hsub, ?_⟩
  apply Finset.Subset.antisymm
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨r, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub r⟩
  · intro q hq
    have hq_sub := (Finset.mem_filter.mp hq).2
    have hs_dvd_L : levelSide s 1 ∣ L := dvd_trans (by rwa [hs_eq]) hℓ_dvd_L
    rcases cubeSites_nonempty (levelSide_pos hs 1) hs_dvd_L q with ⟨x, hxq⟩
    have hxB := hq_sub hxq
    simp only [blockSites, cubeSites, Finset.mem_filter, Finset.mem_univ, true_and] at hxq hxB
    have hq_div : ∀ i : Fin d, (q i).val / m = (B.2 i).val := by
      intro i
      rw [← hxq i, hs_eq, Nat.div_div_eq_div_mul, Nat.mul_comm, hm_mul]
      exact hxB i
    let r : Fin d → Fin m := fun i => ⟨(q i).val % m, Nat.mod_lt _ hm_pos⟩
    refine Finset.mem_image.mpr ⟨r, Finset.mem_univ _, ?_⟩
    funext i
    apply zmod_val_inj
    rw [hemb_val r i]
    dsimp [r]
    rw [← hq_div i, Nat.mul_comm]
    exact Nat.div_add_mod (q i).val m

set_option maxHeartbeats 800000 in
private lemma lemma_5_1_part_a1 {d : ℕ} (hd : 2 ≤ d) {c_iso : ℝ} (hc_iso : 0 < c_iso)
    (h_iso : ∀ (m : ℕ), 1 ≤ m → ∀ A : Finset (Fin d → Fin m),
      c_iso * ((min A.card (m ^ d - A.card) : ℕ) : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
        (((Finset.univ ×ˢ Finset.univ).filter fun p : (Fin d → Fin m) × (Fin d → Fin m) =>
          p.1 ∈ A ∧ p.2 ∉ A ∧ cubeAdj p.1 p.2).card : ℝ))
    {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1 / 16)
    (M s k L : ℕ) (hk : 2 ≤ k) [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hM : 20 ≤ M) (hs : M + 2 ≤ s) (hdiv : levelSide s k ∣ L) (hL : 3 * levelSide s k ≤ L)
    (W : Finset (Torus d L)) :
    let hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
    let lam := leafOf (s := s) hk0 M b W
    let c := (1 / 2 : ℝ) * min (1 / 4 : ℝ) (c_iso / (4 * (d : ℝ)))
    ∀ B ∈ lam.read, lam.label B = some .n →
      c * levelGap b (B.1.val + 1) *
          (((levelSide s (B.1.val + 1) / s : ℕ) : ℝ) ^ (d - 1)) ≤
        (payCountIn (s := s) hk0 lam (blockSites B) : ℝ) := by
  dsimp only
  have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
  letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
  have hs_pos : 0 < s := by omega
  have hs1 : 1 < s := by omega
  set lam := leafOf (s := s) hk0 M b W
  set lbl := blockLabelOf b W
  set rd := runReading (s := s) hk0 M lbl
  let c₀ := min (1 / 4 : ℝ) (c_iso / (4 * (d : ℝ)))
  let c := (1 / 2 : ℝ) * c₀
  have hc_le_c0 : c ≤ c₀ := by
    have hc0_pos : 0 < c₀ := lt_min (by norm_num) (div_pos hc_iso (by positivity))
    dsimp only [c]; linarith
  intro B hB_in hlbl_some
  have hB_rd : B ∈ runReading (s := s) hk0 M (blockLabelOf b W) := hB_in
  have hlbl_n : lbl B = .n := by
    dsimp [lam, leafOf] at hlbl_some
    rw [if_pos hB_rd] at hlbl_some
    exact Option.some.inj hlbl_some
  have hu_gt : levelThresh b (B.1.val + 1) <
      ((W ∩ blockSites B).card : ℝ) / ((blockSites B).card : ℝ) := by
    by_contra hle; push_neg at hle
    dsimp [lbl, blockLabelOf] at hlbl_n
    rw [if_pos hle] at hlbl_n; cases hlbl_n
  have hu_lt : ((W ∩ blockSites B).card : ℝ) / ((blockSites B).card : ℝ) <
      1 - levelThresh b (B.1.val + 1) := by
    by_contra hge; push_neg at hge
    dsimp [lbl, blockLabelOf] at hlbl_n
    rw [if_neg (not_le.mpr hu_gt), if_pos hge] at hlbl_n; cases hlbl_n
  by_cases hB0 : B.1.val = 0
  · rcases B with ⟨⟨jval, hjlt⟩, q₀⟩
    dsimp only at hB0
    subst hB0
    have hkind_n : leafCubeKind hk0 lam q₀ = .n := by
      rw [leafCubeKind_eq]
      unfold cubeKindOf
      have hB0_in : (⟨⟨0, hk0⟩, q₀⟩ : GridBlock d s k L) ∈ rd := hB_in
      rw [if_pos hB0_in]
      exact hlbl_n
    have hpay_ge1 : 1 ≤ payCountIn hk0 lam (blockSites (⟨⟨0, hjlt⟩, q₀⟩ : GridBlock d s k L)) := by
      unfold payCountIn
      have hmem : q₀ ∈ Finset.univ.filter fun q =>
          cubeSites L (levelSide s 1) q ⊆
            blockSites (⟨⟨0, hjlt⟩, q₀⟩ : GridBlock d s k L) ∧
          leafCubeKind hk0 lam q = .n :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _, hkind_n⟩
      exact le_trans (Finset.card_pos.mpr ⟨q₀, hmem⟩) (Nat.le_add_right _ _)
    have hgap : levelGap b 1 = b := by unfold levelGap; rw [if_pos (le_refl 1)]
    have hside : levelSide s 1 / s = 1 := Nat.div_self hs_pos
    change c * levelGap b (0 + 1) * (((levelSide s (0 + 1) / s : ℕ) : ℝ) ^ (d - 1)) ≤ _
    rw [Nat.zero_add, hgap, hside, Nat.cast_one, one_pow, mul_one]
    have hc_le : c ≤ 1 / 4 := le_trans hc_le_c0 (min_le_left _ _)
    have hcb_le1 : c * b ≤ 1 := by nlinarith
    exact le_trans hcb_le1 (by exact_mod_cast hpay_ge1)
  · have hB_pos : 0 < B.1.val := by omega
    have hndeep : ¬ isDeepBlock rd lbl B := by
      intro hdB
      rcases hdB.2.2.1 with he | hh
      · rw [hlbl_n] at he; cases he
      · rw [hlbl_n] at hh; cases hh
    set m := levelSide s (B.1.val + 1) / s
    let base : Fin d → ℕ := fun i => (B.2 i).val * m
    obtain ⟨hm1, hm_le, hinB, himg_eq⟩ := block_subcubeEmb_spec hs_pos hdiv hk0 B
    set γ := levelGap b (B.1.val + 1)
    have hγ_pos : 0 < γ := by
      dsimp [γ, levelGap]
      rw [if_neg (by omega : ¬ B.1.val + 1 ≤ 1)]
      exact mul_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _) hb0
    have hγ_le1 : γ ≤ 1 := by
      unfold γ levelGap
      rw [if_neg (by omega : ¬ B.1.val + 1 ≤ 1)]
      have hz : (1 : ℤ) - ((B.1.val + 1 : ℕ) : ℤ) = -((B.1.val : ℤ)) := by omega
      rw [hz, zpow_neg, zpow_natCast]
      have hinv : ((2 : ℝ) ^ B.1.val)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      nlinarith
    have hpow_cast : (((m : ℕ) : ℝ) ^ (d - 1)) = ((m ^ (d - 1) : ℕ) : ℝ) :=
      (Nat.cast_pow m (d - 1)).symm
    rw [hpow_cast]
    refine le_trans (by gcongr)
      (iso_pay_lower_bound hd hk0 lam (blockSites B) hc_iso h_iso m hm1 hm_le base hinB
        hγ_pos hγ_le1 ?_)
    let emb : (Fin d → Fin m) → Torus d (L / levelSide s 1) := subcubeEmb base
    have hemb_inj : Function.Injective emb := subcubeEmb_inj hm_le base
    let Eset := Finset.univ.filter fun r : Fin d → Fin m => leafCubeKind hk0 lam (emb r) = .e
    let Hset := Finset.univ.filter fun r : Fin d → Fin m => leafCubeKind hk0 lam (emb r) = .h
    let Nset := Finset.univ.filter fun r : Fin d → Fin m => leafCubeKind hk0 lam (emb r) = .n
    by_cases hN_big : (γ / 4) * ((m ^ d : ℕ) : ℝ) ≤ (Nset.card : ℝ)
    · left
      have hm_pow_le : m ^ (d - 1) ≤ m ^ d := Nat.pow_le_pow_right hm1 (by omega)
      calc (γ / 4) * ((m ^ (d - 1) : ℕ) : ℝ)
          ≤ (γ / 4) * ((m ^ d : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hm_pow_le) (by positivity)
        _ ≤ (Nset.card : ℝ) := hN_big
    · right
      push_neg at hN_big
      have hPC : ParentClosed rd := parentClosed_runReading (by omega) hs1 hdiv hk0 M lbl
      have hclosed : ∀ B' ∈ rd, blockSites B' ⊆ blockSites B →
          0 < B'.1.val → ¬ isDeepBlock rd lbl B' → ∀ C ∈ blockChildren B', C ∈ rd :=
        fun B' hB' _ hpos' hnd' => runReading_no_r2 hk0 M lbl hB' hpos' hnd'
      letI : DecidablePred (isDeepBlock rd lbl) := Classical.decPred _
      obtain ⟨hE_dens, hH_dens⟩ :=
        read_block_EH_density_bounds hs_pos hdiv hk0 hb0 W hPC B hB_in hclosed
      change (∑ q ∈ Finset.univ.filter (fun q =>
          cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ cubeKindOf hk0 rd lbl q = .e),
            ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) ≤
        (if B.1.val = 0 then levelThresh b 1
          else if isDeepBlock rd lbl B then levelThresh b (B.1.val + 1)
          else levelThresh b B.1.val) * _ at hE_dens
      change (1 - (if B.1.val = 0 then levelThresh b 1
          else if isDeepBlock rd lbl B then levelThresh b (B.1.val + 1)
          else levelThresh b B.1.val)) * _ ≤
        (∑ q ∈ Finset.univ.filter (fun q =>
          cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ cubeKindOf hk0 rd lbl q = .h),
            ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) at hH_dens
      rw [if_neg hB0, if_neg hndeep] at hE_dens hH_dens
      set kind := cubeKindOf hk0 rd lbl
      have hkind_eq : leafCubeKind hk0 lam = kind := leafCubeKind_eq hk0 M b W
      let cubesB := Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
        cubeSites L (levelSide s 1) q ⊆ blockSites B
      let cubesE := Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
        cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ kind q = .e
      let cubesH := Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
        cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ kind q = .h
      let cubesN := Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
        cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ kind q = .n
      have hcardB : cubesB.card = m ^ d := by
        change (Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
          cubeSites L (levelSide s 1) q ⊆ blockSites B).card = m ^ d
        rw [← himg_eq, Finset.card_image_of_injective _ hemb_inj]; simp [m]
      have hcardE : cubesE.card = Eset.card := by
        have hEq : Eset.image emb = cubesE := by
          ext q; simp only [Eset, cubesE, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, hkind_eq]
          constructor
          · rintro ⟨r, hr, rfl⟩; exact ⟨hinB r, hr⟩
          · rintro ⟨hqB, hke⟩
            have hq_img : q ∈ (Finset.univ : Finset (Fin d → Fin m)).image emb := by
              rw [himg_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqB⟩
            rcases Finset.mem_image.mp hq_img with ⟨r, _, rfl⟩
            exact ⟨r, hke, rfl⟩
        rw [← hEq, Finset.card_image_of_injective _ hemb_inj]
      have hcardH : cubesH.card = Hset.card := by
        have hEq : Hset.image emb = cubesH := by
          ext q; simp only [Hset, cubesH, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, hkind_eq]
          constructor
          · rintro ⟨r, hr, rfl⟩; exact ⟨hinB r, hr⟩
          · rintro ⟨hqB, hkh⟩
            have hq_img : q ∈ (Finset.univ : Finset (Fin d → Fin m)).image emb := by
              rw [himg_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqB⟩
            rcases Finset.mem_image.mp hq_img with ⟨r, _, rfl⟩
            exact ⟨r, hkh, rfl⟩
        rw [← hEq, Finset.card_image_of_injective _ hemb_inj]
      have hcardN : cubesN.card = Nset.card := by
        have hEq : Nset.image emb = cubesN := by
          ext q; simp only [Nset, cubesN, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, hkind_eq]
          constructor
          · rintro ⟨r, hr, rfl⟩; exact ⟨hinB r, hr⟩
          · rintro ⟨hqB, hkn⟩
            have hq_img : q ∈ (Finset.univ : Finset (Fin d → Fin m)).image emb := by
              rw [himg_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqB⟩
            rcases Finset.mem_image.mp hq_img with ⟨r, _, rfl⟩
            exact ⟨r, hkn, rfl⟩
        rw [← hEq, Finset.card_image_of_injective _ hemb_inj]
      have hEHN_sum : Eset.card + Hset.card + Nset.card = m ^ d := by
        have hpart1 : Eset ∪ Hset ∪ Nset = Finset.univ := by
          ext r; simp only [Eset, Hset, Nset, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and, iff_true]
          cases leafCubeKind hk0 lam (emb r) <;> simp
        have hdEH : Disjoint Eset Hset := by
          rw [Finset.disjoint_left]; intro r h1 h2
          have e1 := (Finset.mem_filter.mp h1).2
          have e2 := (Finset.mem_filter.mp h2).2
          rw [e1] at e2; cases e2
        have hdEHN : Disjoint (Eset ∪ Hset) Nset := by
          rw [Finset.disjoint_left]; intro r h12 h3
          have e3 := (Finset.mem_filter.mp h3).2
          rcases Finset.mem_union.mp h12 with h1 | h2
          · have e1 := (Finset.mem_filter.mp h1).2; rw [e1] at e3; cases e3
          · have e2 := (Finset.mem_filter.mp h2).2; rw [e2] at e3; cases e3
        calc Eset.card + Hset.card + Nset.card
            = (Eset ∪ Hset).card + Nset.card := by rw [Finset.card_union_of_disjoint hdEH]
          _ = (Eset ∪ Hset ∪ Nset).card := (Finset.card_union_of_disjoint hdEHN).symm
          _ = (Finset.univ : Finset (Fin d → Fin m)).card := by rw [hpart1]
          _ = m ^ d := by simp
      have hcube_card : ∀ q : Torus d (L / levelSide s 1),
          (cubeSites L (levelSide s 1) q).card = s ^ d := by
        intro q
        have hs_dvd : levelSide s 1 ∣ L :=
          dvd_trans (levelSide_dvd_of_le s (le_refl 1) hk0) hdiv
        simpa [levelSide] using cubeSites_card (levelSide_pos hs_pos 1) hs_dvd q
      have hdisj_cubes : (cubesB : Set (Torus d (L / levelSide s 1))).PairwiseDisjoint
          (cubeSites L (levelSide s 1)) := fun _ _ _ _ hne => cubeSites_disjoint_of_ne hne
      have hbiU : cubesB.biUnion (cubeSites L (levelSide s 1)) = blockSites B :=
        cubesIn_biUnion_eq_blockSites hs_pos hdiv hk0 B
      have hcard_sitesB : (blockSites B).card = m ^ d * s ^ d := by
        rw [← hbiU, Finset.card_biUnion hdisj_cubes]; simp [hcube_card, hcardB]
      have hW_part : (W ∩ blockSites B).card =
          (∑ q ∈ cubesE, (W ∩ cubeSites L (levelSide s 1) q).card) +
          (∑ q ∈ cubesH, (W ∩ cubeSites L (levelSide s 1) q).card) +
          (∑ q ∈ cubesN, (W ∩ cubeSites L (levelSide s 1) q).card) := by
        have htot : (W ∩ blockSites B).card =
            ∑ q ∈ cubesB, (W ∩ cubeSites L (levelSide s 1) q).card := by
          rw [← hbiU, card_inter_biUnion_of_pairwiseDisjoint W cubesB _ hdisj_cubes]
        have hcubes_eq : cubesB = cubesE ∪ cubesH ∪ cubesN := by
          ext q; simp only [cubesB, cubesE, cubesH, cubesN, Finset.mem_union,
            Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hq; cases kind q <;> simp [hq]
          · rintro ((⟨hq, _⟩ | ⟨hq, _⟩) | ⟨hq, _⟩) <;> exact hq
        have hd1 : Disjoint cubesE cubesH := by
          rw [Finset.disjoint_left]; intro q h1 h2
          have e1 := (Finset.mem_filter.mp h1).2.2
          have e2 := (Finset.mem_filter.mp h2).2.2
          rw [e1] at e2; cases e2
        have hd2 : Disjoint (cubesE ∪ cubesH) cubesN := by
          rw [Finset.disjoint_left]; intro q h12 h3
          have e3 := (Finset.mem_filter.mp h3).2.2
          rcases Finset.mem_union.mp h12 with h1 | h2
          · have e1 := (Finset.mem_filter.mp h1).2.2; rw [e1] at e3; cases e3
          · have e2 := (Finset.mem_filter.mp h2).2.2; rw [e2] at e3; cases e3
        rw [htot, hcubes_eq, Finset.sum_union hd2, Finset.sum_union hd1]
      have hW_in_cube_le : ∀ q : Torus d (L / levelSide s 1),
          (W ∩ cubeSites L (levelSide s 1) q).card ≤ s ^ d := fun q =>
        le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq (hcube_card q))
      have hsumH_le : ∑ q ∈ cubesH, (W ∩ cubeSites L (levelSide s 1) q).card ≤
          Hset.card * s ^ d := by
        calc ∑ q ∈ cubesH, (W ∩ cubeSites L (levelSide s 1) q).card
            ≤ ∑ _q ∈ cubesH, s ^ d := Finset.sum_le_sum fun q _ => hW_in_cube_le q
          _ = Hset.card * s ^ d := by simp [hcardH]
      have hsumN_le : ∑ q ∈ cubesN, (W ∩ cubeSites L (levelSide s 1) q).card ≤
          Nset.card * s ^ d := by
        calc ∑ q ∈ cubesN, (W ∩ cubeSites L (levelSide s 1) q).card
            ≤ ∑ _q ∈ cubesN, s ^ d := Finset.sum_le_sum fun q _ => hW_in_cube_le q
          _ = Nset.card * s ^ d := by simp [hcardN]
      have hsd_pos : (0 : ℝ) < ((s ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos hs_pos
      have hmd_pos : (0 : ℝ) < ((m ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos (by omega : 0 < m)
      have hsitesB_pos : (0 : ℝ) < ((blockSites B).card : ℝ) := by
        rw [hcard_sitesB]; exact_mod_cast Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hs_pos)
      have hgap_eq : levelThresh b (B.1.val + 1) - levelThresh b B.1.val = γ := by
        have h := levelThresh_sub_pred (b := b) (j := B.1.val + 1) (by omega)
        simpa using h
      obtain ⟨hbprev_pos, _, _⟩ := levelThresh_bounds hb0 hb1 (by omega : 1 ≤ B.1.val)
      have hW_upper : ((W ∩ blockSites B).card : ℝ) ≤
          (levelThresh b B.1.val * (Eset.card : ℝ) + (Hset.card : ℝ) + (Nset.card : ℝ)) *
            ((s ^ d : ℕ) : ℝ) := by
        have hWR : ((W ∩ blockSites B).card : ℝ) =
            (∑ q ∈ cubesE, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) +
            (∑ q ∈ cubesH, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) +
            (∑ q ∈ cubesN, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) := by
          exact_mod_cast hW_part
        have hE' : ∑ q ∈ cubesE, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ) ≤
            levelThresh b B.1.val * (Eset.card : ℝ) * ((s ^ d : ℕ) : ℝ) := by
          rw [hcardE, Nat.cast_mul] at hE_dens
          linarith
        have hH' : ∑ q ∈ cubesH, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ) ≤
            (Hset.card : ℝ) * ((s ^ d : ℕ) : ℝ) := by exact_mod_cast hsumH_le
        have hN' : ∑ q ∈ cubesN, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ) ≤
            (Nset.card : ℝ) * ((s ^ d : ℕ) : ℝ) := by exact_mod_cast hsumN_le
        linarith
      have hW_lower : ((W ∩ blockSites B).card : ℝ) ≥
          (1 - levelThresh b B.1.val) * (Hset.card : ℝ) * ((s ^ d : ℕ) : ℝ) := by
        have hWR : ((W ∩ blockSites B).card : ℝ) =
            (∑ q ∈ cubesE, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) +
            (∑ q ∈ cubesH, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) +
            (∑ q ∈ cubesN, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) := by
          exact_mod_cast hW_part
        have hH' : (1 - levelThresh b B.1.val) * (Hset.card : ℝ) * ((s ^ d : ℕ) : ℝ) ≤
            ∑ q ∈ cubesH, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ) := by
          rw [hcardH, Nat.cast_mul] at hH_dens
          linarith
        have hE0 : (0 : ℝ) ≤ ∑ q ∈ cubesE, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ) :=
          Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        have hN0 : (0 : ℝ) ≤ ∑ q ∈ cubesN, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ) :=
          Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        linarith
      have hEset_le : Eset.card ≤ m ^ d := by omega
      have hEHN_R : (Eset.card : ℝ) + (Hset.card : ℝ) + (Nset.card : ℝ) = ((m ^ d : ℕ) : ℝ) := by
        exact_mod_cast hEHN_sum
      have hsd_pos : (0 : ℝ) < ((s ^ d : ℕ) : ℝ) := by positivity
      have hComp_ge : (γ / 2) * ((m ^ d : ℕ) : ℝ) ≤ (((m ^ d - Eset.card : ℕ) : ℝ)) := by
        have hu1 : levelThresh b (B.1.val + 1) * ((m ^ d : ℕ) : ℝ) * ((s ^ d : ℕ) : ℝ) <
            ((W ∩ blockSites B).card : ℝ) := by
          have h := (lt_div_iff₀ hsitesB_pos).mp hu_gt
          rw [hcard_sitesB, Nat.cast_mul] at h; linarith
        have hstep1 : levelThresh b (B.1.val + 1) * ((m ^ d : ℕ) : ℝ) <
            levelThresh b B.1.val * (Eset.card : ℝ) + (Hset.card : ℝ) + (Nset.card : ℝ) := by
          exact lt_of_mul_lt_mul_right (by linarith : levelThresh b (B.1.val + 1) * ((m ^ d : ℕ) : ℝ) * ((s ^ d : ℕ) : ℝ) <
            (levelThresh b B.1.val * (Eset.card : ℝ) + (Hset.card : ℝ) + (Nset.card : ℝ)) * ((s ^ d : ℕ) : ℝ))
            (le_of_lt hsd_pos)
        have hstep2 : levelThresh b (B.1.val + 1) * ((m ^ d : ℕ) : ℝ) <
            levelThresh b B.1.val * ((m ^ d : ℕ) : ℝ) + (Hset.card : ℝ) + (Nset.card : ℝ) := by
          have : (Eset.card : ℝ) ≤ ((m ^ d : ℕ) : ℝ) := by exact_mod_cast hEset_le
          have := mul_le_mul_of_nonneg_left this (le_of_lt hbprev_pos)
          linarith
        have hCompR : (((m ^ d - Eset.card : ℕ) : ℝ)) = (Hset.card : ℝ) + (Nset.card : ℝ) := by
          rw [Nat.cast_sub hEset_le]; linarith
        have hgap_eq : levelThresh b (B.1.val + 1) - levelThresh b B.1.val = γ := by
          have := levelThresh_sub_pred (b := b) (j := B.1.val + 1) (by omega)
          simpa [γ] using this
        have hmul_gap : γ * ((m ^ d : ℕ) : ℝ) =
            levelThresh b (B.1.val + 1) * ((m ^ d : ℕ) : ℝ) -
              levelThresh b B.1.val * ((m ^ d : ℕ) : ℝ) := by
          rw [← hgap_eq, sub_mul]
        linarith
      have hE_ge : (γ / 2) * ((m ^ d : ℕ) : ℝ) ≤ (Eset.card : ℝ) := by
        have hu2 : ((W ∩ blockSites B).card : ℝ) <
            (1 - levelThresh b (B.1.val + 1)) * ((m ^ d : ℕ) : ℝ) * ((s ^ d : ℕ) : ℝ) := by
          have h := (div_lt_iff₀ hsitesB_pos).mp hu_lt
          rw [hcard_sitesB, Nat.cast_mul] at h; linarith
        have hstep1 : (1 - levelThresh b B.1.val) * (Hset.card : ℝ) <
            (1 - levelThresh b (B.1.val + 1)) * ((m ^ d : ℕ) : ℝ) := by
          exact lt_of_mul_lt_mul_right (by linarith :
            (1 - levelThresh b B.1.val) * (Hset.card : ℝ) * ((s ^ d : ℕ) : ℝ) <
            (1 - levelThresh b (B.1.val + 1)) * ((m ^ d : ℕ) : ℝ) * ((s ^ d : ℕ) : ℝ))
            (le_of_lt hsd_pos)
        have hstep2 : (1 - levelThresh b B.1.val) * (((m ^ d : ℕ) : ℝ) - (Eset.card : ℝ) - (Nset.card : ℝ)) <
            (1 - levelThresh b (B.1.val + 1)) * ((m ^ d : ℕ) : ℝ) := by
          have hH_eq : (Hset.card : ℝ) = ((m ^ d : ℕ) : ℝ) - (Eset.card : ℝ) - (Nset.card : ℝ) := by
            linarith
          rwa [← hH_eq]
        obtain ⟨_, hbprev_le, _⟩ := levelThresh_bounds hb0 hb1 (by omega : 1 ≤ B.1.val)
        have h1mb_le1 : 1 - levelThresh b B.1.val ≤ 1 := by linarith
        have h1mb_pos : 0 < 1 - levelThresh b B.1.val := by linarith
        have hgap_eq : levelThresh b (B.1.val + 1) - levelThresh b B.1.val = γ := by
          have := levelThresh_sub_pred (b := b) (j := B.1.val + 1) (by omega)
          simpa [γ] using this
        have hstep3 : γ * ((m ^ d : ℕ) : ℝ) <
            (1 - levelThresh b B.1.val) * ((Eset.card : ℝ) + (Nset.card : ℝ)) := by
          have hlin : (1 - levelThresh b B.1.val) * (((m ^ d : ℕ) : ℝ) - (Eset.card : ℝ) - (Nset.card : ℝ)) =
              (1 - levelThresh b B.1.val) * ((m ^ d : ℕ) : ℝ) -
                (1 - levelThresh b B.1.val) * ((Eset.card : ℝ) + (Nset.card : ℝ)) := by ring
          have hdiff_m : (1 - levelThresh b B.1.val) * ((m ^ d : ℕ) : ℝ) -
              (1 - levelThresh b (B.1.val + 1)) * ((m ^ d : ℕ) : ℝ) = γ * ((m ^ d : ℕ) : ℝ) := by
            rw [← hgap_eq]; ring
          linarith
        have hEN_pos : 0 ≤ (Eset.card : ℝ) + (Nset.card : ℝ) := by positivity
        have hstep4 : γ * ((m ^ d : ℕ) : ℝ) < (Eset.card : ℝ) + (Nset.card : ℝ) := by
          have := mul_le_mul_of_nonneg_right h1mb_le1 hEN_pos
          linarith
        linarith
      rw [Nat.cast_min]
      exact le_min hE_ge hComp_ge

set_option maxHeartbeats 800000 in
private lemma block_EHN_fractions {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hd : 1 ≤ d) (hs1 : 1 < s) (hdiv : levelSide s k ∣ L) (hk0 : 0 < k)
    {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1 / 16) (M : ℕ) (W : Finset (Torus d L))
    (B : GridBlock d s k L) (hB_in : B ∈ (leafOf (s := s) hk0 M b W).read) :
    letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
    let lam := leafOf (s := s) hk0 M b W
    let m := levelSide s (B.1.val + 1) / s
    let cubesE := Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
      cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ leafCubeKind hk0 lam q = .e
    let cubesH := Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
      cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ leafCubeKind hk0 lam q = .h
    let cubesN := Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
      cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ leafCubeKind hk0 lam q = .n
    cubesE.card + cubesH.card + cubesN.card = m ^ d ∧
      (lam.label B = some .e → (1 - 2 * b) * (cubesH.card : ℝ) ≤ 2 * b * ((m ^ d : ℕ) : ℝ)) ∧
      (lam.label B = some .h → (1 - 2 * b) * (cubesE.card : ℝ) ≤ 2 * b * ((m ^ d : ℕ) : ℝ)) := by
  letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
  dsimp only
  have hs_pos : 0 < s := by omega
  set lam := leafOf (s := s) hk0 M b W
  set lbl := blockLabelOf b W
  set rd := runReading (s := s) hk0 M lbl
  set kind := cubeKindOf hk0 rd lbl
  have hkind_eq : leafCubeKind hk0 lam = kind := leafCubeKind_eq hk0 M b W
  set m := levelSide s (B.1.val + 1) / s
  let base : Fin d → ℕ := fun i => (B.2 i).val * m
  obtain ⟨hm1, hm_le, hinB, himg_eq⟩ := block_subcubeEmb_spec hs_pos hdiv hk0 B
  have hemb_inj : Function.Injective (subcubeEmb (M_grid := L / levelSide s 1) base) :=
    subcubeEmb_inj hm_le base
  let cubesB := Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
    cubeSites L (levelSide s 1) q ⊆ blockSites B
  let cubesE := Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
    cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ leafCubeKind hk0 lam q = .e
  let cubesH := Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
    cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ leafCubeKind hk0 lam q = .h
  let cubesN := Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
    cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ leafCubeKind hk0 lam q = .n
  have hcardB : cubesB.card = m ^ d := by
    change (Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
      cubeSites L (levelSide s 1) q ⊆ blockSites B).card = m ^ d
    rw [← himg_eq, Finset.card_image_of_injective _ hemb_inj]; simp [m]
  have hpartB : cubesB = cubesE ∪ cubesH ∪ cubesN := by
    ext q; simp only [cubesB, cubesE, cubesH, cubesN, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hq; cases leafCubeKind hk0 lam q <;> simp [hq]
    · rintro ((⟨hq, _⟩ | ⟨hq, _⟩) | ⟨hq, _⟩) <;> exact hq
  have hd1 : Disjoint cubesE cubesH := by
    rw [Finset.disjoint_left]; intro q h1 h2
    have e1 := (Finset.mem_filter.mp h1).2.2
    have e2 := (Finset.mem_filter.mp h2).2.2
    rw [e1] at e2; cases e2
  have hd2 : Disjoint (cubesE ∪ cubesH) cubesN := by
    rw [Finset.disjoint_left]; intro q h12 h3
    have e3 := (Finset.mem_filter.mp h3).2.2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have e1 := (Finset.mem_filter.mp h1).2.2; rw [e1] at e3; cases e3
    · have e2 := (Finset.mem_filter.mp h2).2.2; rw [e2] at e3; cases e3
  have hsum_card : cubesE.card + cubesH.card + cubesN.card = m ^ d := by
    calc cubesE.card + cubesH.card + cubesN.card
        = (cubesE ∪ cubesH).card + cubesN.card := by rw [Finset.card_union_of_disjoint hd1]
      _ = (cubesE ∪ cubesH ∪ cubesN).card := (Finset.card_union_of_disjoint hd2).symm
      _ = cubesB.card := by rw [← hpartB]
      _ = m ^ d := hcardB
  have hPC : ParentClosed rd := parentClosed_runReading hd hs1 hdiv hk0 M lbl
  have hclosed : ∀ B' ∈ rd, blockSites B' ⊆ blockSites B →
      0 < B'.1.val → ¬ isDeepBlock rd lbl B' → ∀ C ∈ blockChildren B', C ∈ rd :=
    fun B' hB' _ hpos' hnd' => runReading_no_r2 hk0 M lbl hB' hpos' hnd'
  letI : DecidablePred (isDeepBlock rd lbl) := Classical.decPred _
  obtain ⟨hE_dens, hH_dens⟩ :=
    read_block_EH_density_bounds hs_pos hdiv hk0 hb0 W hPC B hB_in hclosed
  have hb_sub_le : (if B.1.val = 0 then levelThresh b 1
      else if isDeepBlock rd lbl B then levelThresh b (B.1.val + 1)
      else levelThresh b B.1.val) ≤ 2 * b := by
    split_ifs with h0 hdB
    · exact (levelThresh_bounds hb0 hb1 (le_refl 1)).2.1
    · exact (levelThresh_bounds hb0 hb1 (by omega)).2.1
    · exact (levelThresh_bounds hb0 hb1 (by omega)).2.1
  have hcube_card : ∀ q : Torus d (L / levelSide s 1),
      (cubeSites L (levelSide s 1) q).card = s ^ d := by
    intro q
    have hs_dvd : levelSide s 1 ∣ L :=
      dvd_trans (levelSide_dvd_of_le s (le_refl 1) hk0) hdiv
    simpa [levelSide] using cubeSites_card (levelSide_pos hs_pos 1) hs_dvd q
  have hdisj_cubes : (cubesB : Set (Torus d (L / levelSide s 1))).PairwiseDisjoint
      (cubeSites L (levelSide s 1)) := fun _ _ _ _ hne => cubeSites_disjoint_of_ne hne
  have hbiU : cubesB.biUnion (cubeSites L (levelSide s 1)) = blockSites B :=
    cubesIn_biUnion_eq_blockSites hs_pos hdiv hk0 B
  have hcard_sitesB : (blockSites B).card = m ^ d * s ^ d := by
    rw [← hbiU, Finset.card_biUnion hdisj_cubes]; simp [hcube_card, hcardB]
  have hW_part : (W ∩ blockSites B).card =
      (∑ q ∈ cubesE, (W ∩ cubeSites L (levelSide s 1) q).card) +
      (∑ q ∈ cubesH, (W ∩ cubeSites L (levelSide s 1) q).card) +
      (∑ q ∈ cubesN, (W ∩ cubeSites L (levelSide s 1) q).card) := by
    rw [← hbiU, card_inter_biUnion_of_pairwiseDisjoint W cubesB _ hdisj_cubes,
      hpartB, Finset.sum_union hd2, Finset.sum_union hd1]
  have hsd_pos : (0 : ℝ) < ((s ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos hs_pos
  have hsitesB_pos : (0 : ℝ) < ((blockSites B).card : ℝ) := by
    rw [hcard_sitesB]; exact_mod_cast Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hs_pos)
  obtain ⟨_, hbj_le, _⟩ := levelThresh_bounds hb0 hb1 (by omega : 1 ≤ B.1.val + 1)
  have hcubesE_eq : (Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
      cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ kind q = .e) = cubesE := by
    ext q; simp only [cubesE, hkind_eq]
  have hcubesH_eq : (Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
      cubeSites L (levelSide s 1) q ⊆ blockSites B ∧ kind q = .h) = cubesH := by
    ext q; simp only [cubesH, hkind_eq]
  rw [hcubesE_eq] at hE_dens
  rw [hcubesH_eq] at hH_dens
  have hsd_pos : (0 : ℝ) < ((s ^ d : ℕ) : ℝ) := by positivity
  have hB_rd : B ∈ runReading (s := s) hk0 M (blockLabelOf b W) := hB_in
  refine ⟨hsum_card, ?_, ?_⟩
  · intro hlbl_e
    have he : lbl B = .e := by
      dsimp [lam, leafOf] at hlbl_e; rw [if_pos hB_rd] at hlbl_e
      exact Option.some.inj hlbl_e
    have hW_le : ((W ∩ blockSites B).card : ℝ) ≤
        2 * b * ((m ^ d : ℕ) : ℝ) * ((s ^ d : ℕ) : ℝ) := by
      have h1 := (div_le_iff₀ hsitesB_pos).mp (blockLabelOf_e_le he)
      rw [hcard_sitesB, Nat.cast_mul] at h1
      have htb := (levelThresh_bounds hb0 hb1 (by omega : 1 ≤ B.1.val + 1)).2.1
      have h2 : levelThresh b (B.1.val + 1) * (((m ^ d : ℕ) : ℝ) * ((s ^ d : ℕ) : ℝ)) ≤
          2 * b * (((m ^ d : ℕ) : ℝ) * ((s ^ d : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right htb (by positivity)
      linarith
    have hW_ge : (1 - 2 * b) * (cubesH.card : ℝ) * ((s ^ d : ℕ) : ℝ) ≤
        ((W ∩ blockSites B).card : ℝ) := by
      have h1mb_le : 1 - 2 * b ≤ 1 - (if B.1.val = 0 then levelThresh b 1
          else if isDeepBlock rd (blockLabelOf b W) B then levelThresh b (B.1.val + 1)
          else levelThresh b B.1.val) := by
        have h2 : (if B.1.val = 0 then levelThresh b 1
          else if isDeepBlock rd (blockLabelOf b W) B then levelThresh b (B.1.val + 1)
          else levelThresh b B.1.val) ≤ 2 * b := hb_sub_le
        linarith
      have hH_le : (1 - 2 * b) * ((cubesH.card * s ^ d : ℕ) : ℝ) ≤
          ∑ q ∈ cubesH, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right h1mb_le (by positivity)) hH_dens
      rw [Nat.cast_mul] at hH_le
      have hWR : ((W ∩ blockSites B).card : ℝ) =
          (∑ q ∈ cubesE, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) +
          (∑ q ∈ cubesH, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) +
          (∑ q ∈ cubesN, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) := by
        exact_mod_cast hW_part
      have hE0 : (0 : ℝ) ≤ ∑ q ∈ cubesE, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hN0 : (0 : ℝ) ≤ ∑ q ∈ cubesN, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      linarith
    exact le_of_mul_le_mul_right (by linarith :
      (1 - 2 * b) * (cubesH.card : ℝ) * ((s ^ d : ℕ) : ℝ) ≤
      2 * b * ((m ^ d : ℕ) : ℝ) * ((s ^ d : ℕ) : ℝ)) hsd_pos
  · intro hlbl_h
    have hh : lbl B = .h := by
      dsimp [lam, leafOf] at hlbl_h; rw [if_pos hB_rd] at hlbl_h
      exact Option.some.inj hlbl_h
    have hW_ge : (1 - 2 * b) * ((m ^ d : ℕ) : ℝ) * ((s ^ d : ℕ) : ℝ) ≤
        ((W ∩ blockSites B).card : ℝ) := by
      have h1 := (le_div_iff₀ hsitesB_pos).mp (blockLabelOf_h_ge hh)
      rw [hcard_sitesB, Nat.cast_mul] at h1
      have htb := (levelThresh_bounds hb0 hb1 (by omega : 1 ≤ B.1.val + 1)).2.1
      have h2 : (1 - 2 * b) * (((m ^ d : ℕ) : ℝ) * ((s ^ d : ℕ) : ℝ)) ≤
          (1 - levelThresh b (B.1.val + 1)) * (((m ^ d : ℕ) : ℝ) * ((s ^ d : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hW_in_cube_le : ∀ q : Torus d (L / levelSide s 1),
        (W ∩ cubeSites L (levelSide s 1) q).card ≤ s ^ d := fun q =>
      le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq (hcube_card q))
    have hHN_le : (∑ q ∈ cubesH, (W ∩ cubeSites L (levelSide s 1) q).card) +
        (∑ q ∈ cubesN, (W ∩ cubeSites L (levelSide s 1) q).card) ≤
        (cubesH.card + cubesN.card) * s ^ d := by
      have h1 : ∑ q ∈ cubesH, (W ∩ cubeSites L (levelSide s 1) q).card ≤ cubesH.card * s ^ d := by
        calc ∑ q ∈ cubesH, (W ∩ cubeSites L (levelSide s 1) q).card
            ≤ ∑ _q ∈ cubesH, s ^ d := Finset.sum_le_sum fun q _ => hW_in_cube_le q
          _ = cubesH.card * s ^ d := by simp
      have h2 : ∑ q ∈ cubesN, (W ∩ cubeSites L (levelSide s 1) q).card ≤ cubesN.card * s ^ d := by
        calc ∑ q ∈ cubesN, (W ∩ cubeSites L (levelSide s 1) q).card
            ≤ ∑ _q ∈ cubesN, s ^ d := Finset.sum_le_sum fun q _ => hW_in_cube_le q
          _ = cubesN.card * s ^ d := by simp
      linarith [Nat.add_mul cubesH.card cubesN.card (s ^ d)]
    have hW_le : ((W ∩ blockSites B).card : ℝ) ≤
        (2 * b * (cubesE.card : ℝ) + ((m ^ d : ℕ) : ℝ) - (cubesE.card : ℝ)) *
          ((s ^ d : ℕ) : ℝ) := by
      have hb_sub_le' : (if B.1.val = 0 then levelThresh b 1
          else if isDeepBlock rd (blockLabelOf b W) B then levelThresh b (B.1.val + 1)
          else levelThresh b B.1.val) ≤ 2 * b := hb_sub_le
      have hE_le : ∑ q ∈ cubesE, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ) ≤
          2 * b * ((cubesE.card * s ^ d : ℕ) : ℝ) :=
        le_trans hE_dens (mul_le_mul_of_nonneg_right hb_sub_le' (by positivity))
      rw [Nat.cast_mul] at hE_le
      have hWR : ((W ∩ blockSites B).card : ℝ) =
          (∑ q ∈ cubesE, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) +
          ((∑ q ∈ cubesH, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) +
           (∑ q ∈ cubesN, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ))) := by
        have h : ((W ∩ blockSites B).card : ℝ) =
            (∑ q ∈ cubesE, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) +
            (∑ q ∈ cubesH, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) +
            (∑ q ∈ cubesN, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) := by
          exact_mod_cast hW_part
        linarith
      have hHNR : (∑ q ∈ cubesH, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) +
          (∑ q ∈ cubesN, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) ≤
          ((cubesH.card : ℝ) + (cubesN.card : ℝ)) * ((s ^ d : ℕ) : ℝ) := by
        exact_mod_cast hHN_le
      have hsumR : (cubesE.card : ℝ) + (cubesH.card : ℝ) + (cubesN.card : ℝ) =
          ((m ^ d : ℕ) : ℝ) := by exact_mod_cast hsum_card
      have hHNR' : (∑ q ∈ cubesH, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) +
          (∑ q ∈ cubesN, ((W ∩ cubeSites L (levelSide s 1) q).card : ℝ)) ≤
          (((m ^ d : ℕ) : ℝ) - (cubesE.card : ℝ)) * ((s ^ d : ℕ) : ℝ) := by
        have : (cubesH.card : ℝ) + (cubesN.card : ℝ) = ((m ^ d : ℕ) : ℝ) - (cubesE.card : ℝ) := by linarith
        rwa [this] at hHNR
      linarith
    have hdiv_sd : (1 - 2 * b) * ((m ^ d : ℕ) : ℝ) ≤
        2 * b * (cubesE.card : ℝ) + ((m ^ d : ℕ) : ℝ) - (cubesE.card : ℝ) :=
      le_of_mul_le_mul_right (by linarith :
        (1 - 2 * b) * ((m ^ d : ℕ) : ℝ) * ((s ^ d : ℕ) : ℝ) ≤
        (2 * b * (cubesE.card : ℝ) + ((m ^ d : ℕ) : ℝ) - (cubesE.card : ℝ)) * ((s ^ d : ℕ) : ℝ)) hsd_pos
    linarith

private lemma lemma_5_1_part_a2 {d : ℕ} (hd : 2 ≤ d) {c_iso : ℝ} (hc_iso : 0 < c_iso)
    (h_iso : ∀ (m : ℕ), 1 ≤ m → ∀ A : Finset (Fin d → Fin m),
      c_iso * ((min A.card (m ^ d - A.card) : ℕ) : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
        (((Finset.univ ×ˢ Finset.univ).filter fun p : (Fin d → Fin m) × (Fin d → Fin m) =>
          p.1 ∈ A ∧ p.2 ∉ A ∧ cubeAdj p.1 p.2).card : ℝ))
    {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1 / 16)
    (M s k L : ℕ) (hk : 2 ≤ k) [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hM : 20 ≤ M) (hs : M + 2 ≤ s) (hdiv : levelSide s k ∣ L) (hL : 3 * levelSide s k ≤ L)
    (W : Finset (Torus d L)) :
    let hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
    let lam := leafOf (s := s) hk0 M b W
    let c := (1 / 2 : ℝ) * min (1 / 4 : ℝ) (c_iso / (4 * (d : ℝ)))
    ∀ (j : Fin k) (c₁ c₂ : Torus d (L / levelSide s (j.val + 1))),
      gridNeighbor c₁ c₂ →
      (⟨j, c₁⟩ : GridBlock d s k L) ∈ lam.read →
      (⟨j, c₂⟩ : GridBlock d s k L) ∈ lam.read →
      lam.label ⟨j, c₁⟩ = some .e →
      lam.label ⟨j, c₂⟩ = some .h →
      ∀ (corner : Torus d (L / levelSide s (j.val + 1))),
        let cube2d : Finset (Torus d (L / levelSide s (j.val + 1))) :=
          (Finset.univ : Finset (Fin d → Fin 2)).image fun δ i =>
            corner i + ((δ i).val : ZMod (L / levelSide s (j.val + 1)))
        c₁ ∈ cube2d → c₂ ∈ cube2d →
        let B0 : Finset (Torus d L) := cube2d.biUnion fun c' => blockSites ⟨j, c'⟩
        c * (((levelSide s (j.val + 1) / s : ℕ) : ℝ) ^ (d - 1)) ≤
          (payCountIn (s := s) hk0 lam B0 : ℝ) := by
  dsimp only
  have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
  letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
  have hs_pos : 0 < s := by omega
  have hs1 : 1 < s := by omega
  set lam := leafOf (s := s) hk0 M b W
  let c₀ := min (1 / 4 : ℝ) (c_iso / (4 * (d : ℝ)))
  let c := (1 / 2 : ℝ) * c₀
  intro j c₁ c₂ hnbr hc₁_in hc₂_in hlbl₁ hlbl₂ corner hc₁_mem hc₂_mem
  let ℓ := levelSide s (j.val + 1)
  let m := ℓ / s
  let cube2d : Finset (Torus d (L / ℓ)) :=
    (Finset.univ : Finset (Fin d → Fin 2)).image fun δ i =>
      corner i + ((δ i).val : ZMod (L / ℓ))
  let B0 : Finset (Torus d L) := cube2d.biUnion fun c' => blockSites ⟨j, c'⟩
  have hs_eq : levelSide s 1 = s := rfl
  have hs_dvd_ℓ : s ∣ ℓ := by
    rw [← hs_eq]; exact levelSide_dvd_of_le s (le_refl 1) (by omega)
  have hm_mul : m * s = ℓ := Nat.div_mul_cancel hs_dvd_ℓ
  have hℓ_pos : 0 < ℓ := levelSide_pos hs_pos _
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, zero_mul] at hm_mul; omega
    · exact hpos
  have hℓ_dvd_k : ℓ ∣ levelSide s k := levelSide_dvd_of_le s (by omega) j.isLt
  have hℓ_le_k : ℓ ≤ levelSide s k := Nat.le_of_dvd (levelSide_pos hs_pos k) hℓ_dvd_k
  have h3ℓ_le_L : 3 * ℓ ≤ L := le_trans (Nat.mul_le_mul_left 3 hℓ_le_k) hL
  have hℓ_dvd_L : ℓ ∣ L := dvd_trans hℓ_dvd_k hdiv
  have h3_le_Lℓ : 3 ≤ L / ℓ := (Nat.le_div_iff_mul_le hℓ_pos).mpr h3ℓ_le_L
  have hdiv_eq : L / s = (L / ℓ) * m := by
    have hL_eq : L = ((L / ℓ) * m) * s := by
      calc L = (L / ℓ) * ℓ := (Nat.div_mul_cancel hℓ_dvd_L).symm
        _ = (L / ℓ) * (m * s) := by rw [hm_mul]
        _ = ((L / ℓ) * m) * s := by ring
    conv_lhs => rw [hL_eq]
    exact Nat.mul_div_cancel _ hs_pos
  have h2m_le : 2 * m ≤ L / levelSide s 1 := by
    rw [hs_eq, hdiv_eq]
    exact Nat.mul_le_mul_right m (by omega : 2 ≤ L / ℓ)
  let base : Fin d → ℕ := fun i => (corner i).val * m
  let emb2m : (Fin d → Fin (2 * m)) → Torus d (L / levelSide s 1) := subcubeEmb base
  have hemb2m_inj : Function.Injective emb2m := subcubeEmb_inj h2m_le base
  have hcast_corner : ∀ (δ : Fin d → Fin 2) (r : Fin d → Fin m),
      subcubeEmb (M_grid := L / levelSide s 1)
          (fun i => ((corner i + ((δ i).val : ZMod (L / ℓ))).val) * m) r =
        emb2m (fun i => ⟨(δ i).val * m + (r i).val, by
          have hδ : (δ i).val ≤ 1 := Nat.le_of_lt_succ (δ i).isLt
          have hr : (r i).val < m := (r i).isLt
          nlinarith⟩) := by
    intro δ r
    funext i
    dsimp [subcubeEmb, emb2m, base]
    have h1 : (((corner i).val : ZMod (L / ℓ)) + ((δ i).val : ZMod (L / ℓ))) =
        corner i + ((δ i).val : ZMod (L / ℓ)) := by
      rw [zmod_natCast_val]
    by_cases hwrap : (corner i).val + (δ i).val < L / ℓ
    · have hval : (corner i + ((δ i).val : ZMod (L / ℓ))).val =
          (corner i).val + (δ i).val := by
        rw [← h1, ← Nat.cast_add, zmod_val_natCast_of_lt hwrap]
      rw [hval]
      have hnat : ((corner i).val + (δ i).val) * m + (r i).val =
          (corner i).val * m + ((δ i).val * m + (r i).val) := by ring
      rw [hnat]
    · have hδ1 : (δ i).val = 1 := by
        have h1' := (δ i).isLt
        have h2' : (corner i).val < L / ℓ := zmod_val_lt (corner i)
        omega
      have hci : (corner i).val + 1 = L / ℓ := by
        have h2' : (corner i).val < L / ℓ := zmod_val_lt (corner i)
        omega
      have hval0 : (corner i + ((δ i).val : ZMod (L / ℓ))).val = 0 := by
        rw [← h1, ← Nat.cast_add, hδ1, hci, ZMod.natCast_self, ZMod.val_zero]
      rw [hval0, zero_mul, zero_add, hδ1, one_mul]
      have hLs : (corner i).val * m + m = L / levelSide s 1 := by
        calc (corner i).val * m + m = ((corner i).val + 1) * m := by ring
          _ = (L / ℓ) * m := by rw [hci]
          _ = L / s := hdiv_eq.symm
          _ = L / levelSide s 1 := by rw [hs_eq]
      have hnat : (corner i).val * m + (m + (r i).val) =
          L / levelSide s 1 + (r i).val := by
        rw [← hLs]; ring
      rw [hnat, Nat.cast_add, ZMod.natCast_self, zero_add]
  have hinB0 : ∀ R : Fin d → Fin (2 * m),
      cubeSites L (levelSide s 1) (emb2m R) ⊆ B0 := by
    intro R
    let δ : Fin d → Fin 2 := fun i => ⟨(R i).val / m, by
      rw [Nat.div_lt_iff_lt_mul hm_pos]; exact (R i).isLt⟩
    let r : Fin d → Fin m := fun i => ⟨(R i).val % m, Nat.mod_lt _ hm_pos⟩
    have hR_eq : (fun i => (⟨(δ i).val * m + (r i).val, by
        have hδ : (δ i).val ≤ 1 := Nat.le_of_lt_succ (δ i).isLt
        have hr : (r i).val < m := (r i).isLt
        nlinarith⟩ : Fin (2 * m))) = R := by
      funext i; ext; dsimp [δ, r]
      rw [Nat.mul_comm]; exact Nat.div_add_mod (R i).val m
    let c' : Torus d (L / ℓ) := fun i => corner i + ((δ i).val : ZMod (L / ℓ))
    have hc'_mem : c' ∈ cube2d := Finset.mem_image.mpr ⟨δ, Finset.mem_univ _, rfl⟩
    obtain ⟨_, _, hsub_c', _⟩ := block_subcubeEmb_spec hs_pos hdiv hk0 (⟨j, c'⟩ : GridBlock d s k L)
    have hEq_emb : subcubeEmb (M_grid := L / levelSide s 1) (fun i => (c' i).val * m) r =
        emb2m R := by
      rw [hcast_corner δ r, hR_eq]
    intro x hx
    rw [← hEq_emb] at hx
    exact Finset.mem_biUnion.mpr ⟨c', hc'_mem, hsub_c' r hx⟩
  let γ : ℝ := (2 : ℝ) ^ (-(d : ℝ))
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos (by norm_num) _
  have hγ_le1 : γ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg d))
  have hiso_B0 := iso_pay_lower_bound hd hk0 lam B0 hc_iso h_iso (2 * m) (by omega) h2m_le
    base hinB0 hγ_pos hγ_le1
  have hmain_case :
      let Eset := Finset.univ.filter fun R : Fin d → Fin (2 * m) =>
        leafCubeKind hk0 lam (emb2m R) = .e
      let Nset := Finset.univ.filter fun R : Fin d → Fin (2 * m) =>
        leafCubeKind hk0 lam (emb2m R) = .n
      (γ / 4) * (((2 * m) ^ (d - 1) : ℕ) : ℝ) ≤ (Nset.card : ℝ) ∨
        (γ / 2) * (((2 * m) ^ d : ℕ) : ℝ) ≤
          ((min Eset.card ((2 * m) ^ d - Eset.card) : ℕ) : ℝ) := by
    dsimp only
    let Eset := Finset.univ.filter fun R : Fin d → Fin (2 * m) =>
      leafCubeKind hk0 lam (emb2m R) = .e
    let Nset := Finset.univ.filter fun R : Fin d → Fin (2 * m) =>
      leafCubeKind hk0 lam (emb2m R) = .n
    rcases Finset.mem_image.mp hc₁_mem with ⟨δ₁, _, hδ₁_eq⟩
    rcases Finset.mem_image.mp hc₂_mem with ⟨δ₂, _, hδ₂_eq⟩
    obtain ⟨hsum₁, hHe₁, _⟩ :=
      block_EHN_fractions (by omega) hs1 hdiv hk0 hb0 hb1 M W ⟨j, c₁⟩ hc₁_in
    obtain ⟨hsum₂, _, hEh₂⟩ :=
      block_EHN_fractions (by omega) hs1 hdiv hk0 hb0 hb1 M W ⟨j, c₂⟩ hc₂_in
    have hHe₁' := hHe₁ hlbl₁
    have hEh₂' := hEh₂ hlbl₂
    let cubesE₁ := Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
      cubeSites L (levelSide s 1) q ⊆ blockSites (⟨j, c₁⟩ : GridBlock d s k L) ∧
        leafCubeKind hk0 lam q = .e
    let cubesH₁ := Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
      cubeSites L (levelSide s 1) q ⊆ blockSites (⟨j, c₁⟩ : GridBlock d s k L) ∧
        leafCubeKind hk0 lam q = .h
    let cubesN₁ := Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
      cubeSites L (levelSide s 1) q ⊆ blockSites (⟨j, c₁⟩ : GridBlock d s k L) ∧
        leafCubeKind hk0 lam q = .n
    let cubesE₂ := Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
      cubeSites L (levelSide s 1) q ⊆ blockSites (⟨j, c₂⟩ : GridBlock d s k L) ∧
        leafCubeKind hk0 lam q = .e
    let cubesH₂ := Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
      cubeSites L (levelSide s 1) q ⊆ blockSites (⟨j, c₂⟩ : GridBlock d s k L) ∧
        leafCubeKind hk0 lam q = .h
    let cubesN₂ := Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
      cubeSites L (levelSide s 1) q ⊆ blockSites (⟨j, c₂⟩ : GridBlock d s k L) ∧
        leafCubeKind hk0 lam q = .n
    have hsub_block_in_2m : ∀ (c' : Torus d (L / ℓ)) (δ : Fin d → Fin 2),
        (fun i => corner i + ((δ i).val : ZMod (L / ℓ))) = c' →
        ∀ (target : BlockLabel),
          (Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
            cubeSites L (levelSide s 1) q ⊆ blockSites (⟨j, c'⟩ : GridBlock d s k L) ∧
              leafCubeKind hk0 lam q = target) ⊆
          (Finset.univ.filter fun R : Fin d → Fin (2 * m) =>
            leafCubeKind hk0 lam (emb2m R) = target).image emb2m := by
      intro c' δ hδ target q hq
      rcases Finset.mem_filter.mp hq with ⟨_, hq_sub, hq_kind⟩
      obtain ⟨_, _, _, himg_c'⟩ := block_subcubeEmb_spec hs_pos hdiv hk0 (⟨j, c'⟩ : GridBlock d s k L)
      have hq_in : q ∈ (Finset.univ : Finset (Fin d → Fin m)).image
          (subcubeEmb (fun i => (c' i).val * m)) := by
        rw [himg_c']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_sub⟩
      rcases Finset.mem_image.mp hq_in with ⟨r, _, rfl⟩
      subst hδ
      rw [hcast_corner δ r]
      refine Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rwa [← hcast_corner δ r]
    have hN1_le : cubesN₁.card ≤ Nset.card := by
      rw [← Finset.card_image_of_injective Nset hemb2m_inj]
      exact Finset.card_le_card (hsub_block_in_2m c₁ δ₁ hδ₁_eq .n)
    have hN2_le : cubesN₂.card ≤ Nset.card := by
      rw [← Finset.card_image_of_injective Nset hemb2m_inj]
      exact Finset.card_le_card (hsub_block_in_2m c₂ δ₂ hδ₂_eq .n)
    have hE1_le : cubesE₁.card ≤ Eset.card := by
      rw [← Finset.card_image_of_injective Eset hemb2m_inj]
      exact Finset.card_le_card (hsub_block_in_2m c₁ δ₁ hδ₁_eq .e)
    have hComp2_le : cubesH₂.card + cubesN₂.card ≤ (2 * m) ^ d - Eset.card := by
      let CompSet := Finset.univ.filter fun R : Fin d → Fin (2 * m) =>
        leafCubeKind hk0 lam (emb2m R) ≠ .e
      have hComp_card : CompSet.card = (2 * m) ^ d - Eset.card := by
        have hpart : Eset ∪ CompSet = Finset.univ := by
          ext R; simp only [Eset, CompSet, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and]; exact iff_true_intro (em _)
        have hdisj : Disjoint Eset CompSet := by
          rw [Finset.disjoint_left]; intro R h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hsum : Eset.card + CompSet.card = (2 * m) ^ d := by
          calc Eset.card + CompSet.card = (Eset ∪ CompSet).card :=
                (Finset.card_union_of_disjoint hdisj).symm
            _ = (Finset.univ : Finset (Fin d → Fin (2 * m))).card := by rw [hpart]
            _ = (2 * m) ^ d := by simp
        omega
      rw [← hComp_card, ← Finset.card_image_of_injective CompSet hemb2m_inj]
      have hdHN : Disjoint cubesH₂ cubesN₂ := by
        rw [Finset.disjoint_left]; intro q h1 h2
        have e1 := (Finset.mem_filter.mp h1).2.2
        have e2 := (Finset.mem_filter.mp h2).2.2
        rw [e1] at e2; cases e2
      rw [← Finset.card_union_of_disjoint hdHN]
      apply Finset.card_le_card
      intro q hq
      rcases Finset.mem_union.mp hq with hqH | hqN
      · rcases Finset.mem_image.mp (hsub_block_in_2m c₂ δ₂ hδ₂_eq .h hqH) with ⟨R, hR, rfl⟩
        refine Finset.mem_image.mpr ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rw [(Finset.mem_filter.mp hR).2]; decide
      · rcases Finset.mem_image.mp (hsub_block_in_2m c₂ δ₂ hδ₂_eq .n hqN) with ⟨R, hR, rfl⟩
        refine Finset.mem_image.mpr ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rw [(Finset.mem_filter.mp hR).2]; decide
    have hγ_pow : γ * (((2 * m) ^ d : ℕ) : ℝ) = ((m ^ d : ℕ) : ℝ) := by
      dsimp [γ]
      rw [Nat.mul_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_two,
        ← Real.rpow_natCast (2 : ℝ) d, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        neg_add_cancel, Real.rpow_zero, one_mul]
    have hγ_pow_sub : γ * (((2 * m) ^ (d - 1) : ℕ) : ℝ) ≤ ((m ^ (d - 1) : ℕ) : ℝ) := by
      have h2pow_le : (2 : ℝ) ^ (d - 1) ≤ (2 : ℝ) ^ d :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h1 : γ * ((2 ^ d : ℕ) : ℝ) = 1 := by
        dsimp [γ]
        rw [Nat.cast_pow, Nat.cast_two, ← Real.rpow_natCast (2 : ℝ) d,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
      rw [Nat.mul_pow, Nat.cast_mul]
      calc γ * (((2 ^ (d - 1) : ℕ) : ℝ) * ((m ^ (d - 1) : ℕ) : ℝ))
          = (γ * ((2 ^ (d - 1) : ℕ) : ℝ)) * ((m ^ (d - 1) : ℕ) : ℝ) := by ring
        _ ≤ (γ * ((2 ^ d : ℕ) : ℝ)) * ((m ^ (d - 1) : ℕ) : ℝ) := by
            gcongr; omega
        _ = ((m ^ (d - 1) : ℕ) : ℝ) := by rw [h1, one_mul]
    by_cases hN_case : (1 / 4 : ℝ) * ((m ^ d : ℕ) : ℝ) ≤ (cubesN₁.card : ℝ) ∨
        (1 / 4 : ℝ) * ((m ^ d : ℕ) : ℝ) ≤ (cubesN₂.card : ℝ)
    · left
      have hm_le_pow : ((m ^ (d - 1) : ℕ) : ℝ) ≤ ((m ^ d : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ m) (by omega)
      rcases hN_case with hN1 | hN2
      · have hN1R : (cubesN₁.card : ℝ) ≤ (Nset.card : ℝ) := by exact_mod_cast hN1_le
        linarith
      · have hN2R : (cubesN₂.card : ℝ) ≤ (Nset.card : ℝ) := by exact_mod_cast hN2_le
        linarith
    · right
      push_neg at hN_case
      rcases hN_case with ⟨hN1_lt, hN2_lt⟩
      have hsum1R : (cubesE₁.card : ℝ) + (cubesH₁.card : ℝ) + (cubesN₁.card : ℝ) =
          ((m ^ d : ℕ) : ℝ) := by exact_mod_cast hsum₁
      have hsum2R : (cubesE₂.card : ℝ) + (cubesH₂.card : ℝ) + (cubesN₂.card : ℝ) =
          ((m ^ d : ℕ) : ℝ) := by exact_mod_cast hsum₂
      have hH1_bound : (cubesH₁.card : ℝ) ≤ (1 / 7 : ℝ) * ((m ^ d : ℕ) : ℝ) := by
        nlinarith
      have hE2_bound : (cubesE₂.card : ℝ) ≤ (1 / 7 : ℝ) * ((m ^ d : ℕ) : ℝ) := by
        nlinarith
      have hE1_ge : (1 / 2 : ℝ) * ((m ^ d : ℕ) : ℝ) ≤ (Eset.card : ℝ) := by
        have hE1R : (cubesE₁.card : ℝ) ≤ (Eset.card : ℝ) := by exact_mod_cast hE1_le
        linarith
      have hComp_ge : (1 / 2 : ℝ) * ((m ^ d : ℕ) : ℝ) ≤
          ((((2 * m) ^ d - Eset.card : ℕ) : ℝ)) := by
        have hCompR : (cubesH₂.card : ℝ) + (cubesN₂.card : ℝ) ≤
            ((((2 * m) ^ d - Eset.card : ℕ) : ℝ)) := by exact_mod_cast hComp2_le
        linarith
      have hlhs_eq : (γ / 2) * (((2 * m) ^ d : ℕ) : ℝ) = (1 / 2 : ℝ) * ((m ^ d : ℕ) : ℝ) := by
        linarith [hγ_pow]
      rw [hlhs_eq, Nat.cast_min]
      exact le_min hE1_ge hComp_ge
  have hres := hiso_B0 hmain_case
  have hγ_eq : γ * (((2 * m) ^ (d - 1) : ℕ) : ℝ) = (1 / 2 : ℝ) * ((m ^ (d - 1) : ℕ) : ℝ) := by
    dsimp [γ]
    rw [Nat.mul_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_two,
      ← Real.rpow_natCast (2 : ℝ) (d - 1), ← mul_assoc,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hexp : -(d : ℝ) + ((d - 1 : ℕ) : ℝ) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
    rw [hexp]
    norm_num
  have hpow_cast : (((m : ℕ) : ℝ) ^ (d - 1)) = ((m ^ (d - 1) : ℕ) : ℝ) :=
    (Nat.cast_pow m (d - 1)).symm
  rw [hpow_cast]
  have hres' : c₀ * (γ * (((2 * m) ^ (d - 1) : ℕ) : ℝ)) ≤ (payCountIn hk0 lam B0 : ℝ) := by
    linarith [hres]
  rw [hγ_eq] at hres'
  linarith

private lemma foldl_base_lt {d L : ℕ} (f : Fin d → ℕ) (hf : ∀ i, f i < L + 1) :
    Fin.foldl d (fun acc i => acc * (L + 1) + f i) 0 < (L + 1) ^ d := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ_last, pow_succ]
    have hprev : Fin.foldl n (fun acc i => acc * (L + 1) + f i.castSucc) 0 < (L + 1) ^ n :=
      ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have hlast : f (Fin.last n) < L + 1 := hf (Fin.last n)
    have hmul : (Fin.foldl n (fun acc i => acc * (L + 1) + f i.castSucc) 0 + 1) * (L + 1) ≤
        (L + 1) ^ n * (L + 1) := Nat.mul_le_mul_right (L + 1) hprev
    linarith

private lemma blockKey_level_le {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    {B₁ B₂ : GridBlock d s k L} (h : blockKey B₁ ≤ blockKey B₂) :
    B₂.1.val ≤ B₁.1.val := by
  have hlt : ∀ B : GridBlock d s k L,
      Fin.foldl d (fun acc i => acc * (L + 1) + (B.2 i).val) 0 < (L + 1) ^ d := by
    intro B
    refine foldl_base_lt (fun i => (B.2 i).val) fun i => ?_
    haveI : NeZero (L / levelSide s (B.1.val + 1)) := hgrid B.1
    have h1 : (B.2 i).val < L / levelSide s (B.1.val + 1) := zmod_val_lt (B.2 i)
    have h2 : L / levelSide s (B.1.val + 1) ≤ L := Nat.div_le_self L _
    omega
  have h1 : (k - 1 - B₁.1.val) * (L + 1) ^ d ≤ blockKey B₁ := Nat.le_add_right _ _
  have h2 : blockKey B₂ < (k - 1 - B₂.1.val + 1) * (L + 1) ^ d := by
    unfold blockKey
    have := hlt B₂
    rw [Nat.add_mul, one_mul]
    omega
  have h3 : (k - 1 - B₁.1.val) * (L + 1) ^ d < (k - 1 - B₂.1.val + 1) * (L + 1) ^ d :=
    lt_of_le_of_lt (le_trans h1 h) h2
  have h4 : k - 1 - B₁.1.val < k - 1 - B₂.1.val + 1 :=
    Nat.lt_of_mul_lt_mul_right h3
  have hlt1 := B₁.1.isLt
  have hlt2 := B₂.1.isLt
  omega

private lemma pickFirstBlock_min_key {d s k L : ℕ}
    (cands : Finset (GridBlock d s k L)) (h : cands.Nonempty)
    {D : GridBlock d s k L} (hD : D ∈ cands) :
    blockKey (pickFirstBlock cands h) ≤ blockKey D := by
  unfold pickFirstBlock
  have hspec := Classical.choose_spec
    (Finset.mem_image.mp (Finset.min'_mem (cands.image blockKey) (h.image blockKey)))
  rw [hspec.2]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨D, hD, rfl⟩)

private lemma payCountIn_mono {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk0 : 0 < k) (lam : Leaf d s k L) {A₁ A₂ : Finset (Torus d L)} (hsub : A₁ ⊆ A₂) :
    payCountIn hk0 lam A₁ ≤ payCountIn hk0 lam A₂ := by
  letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
  unfold payCountIn
  dsimp only
  refine Nat.add_le_add ?_ ?_
  · refine Finset.card_le_card fun q hq => ?_
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, hq.2.1.trans hsub, hq.2.2⟩
  · refine Finset.card_le_card fun p hp => ?_
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1.trans hsub, hp.2.2.1.trans hsub, hp.2.2.2⟩

private lemma payCountIn_ge_one_of_n {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk0 : 0 < k) (lam : Leaf d s k L) (A : Finset (Torus d L))
    (q : Torus d (L / levelSide s 1))
    (hqA : cubeSites L (levelSide s 1) q ⊆ A)
    (hqn : leafCubeKind hk0 lam q = .n) :
    1 ≤ payCountIn hk0 lam A := by
  letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
  unfold payCountIn
  dsimp only
  have hmem : q ∈ Finset.univ.filter fun q' : Torus d (L / levelSide s 1) =>
      cubeSites L (levelSide s 1) q' ⊆ A ∧ leafCubeKind hk0 lam q' = .n :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqA, hqn⟩
  have hc : 1 ≤ (Finset.univ.filter fun q' : Torus d (L / levelSide s 1) =>
      cubeSites L (levelSide s 1) q' ⊆ A ∧ leafCubeKind hk0 lam q' = .n).card :=
    Finset.one_le_card.mpr ⟨q, hmem⟩
  omega

private lemma payCountIn_ge_one_of_eh {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk0 : 0 < k) (lam : Leaf d s k L) (A : Finset (Torus d L))
    (q₁ q₂ : Torus d (L / levelSide s 1))
    (hq₁A : cubeSites L (levelSide s 1) q₁ ⊆ A)
    (hq₂A : cubeSites L (levelSide s 1) q₂ ⊆ A)
    (hnbr : gridNeighbor q₁ q₂)
    (h1 : leafCubeKind hk0 lam q₁ = .e) (h2 : leafCubeKind hk0 lam q₂ = .h) :
    1 ≤ payCountIn hk0 lam A := by
  letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
  unfold payCountIn
  dsimp only
  have hmem : (q₁, q₂) ∈ (Finset.univ.product Finset.univ).filter fun p =>
      cubeSites L (levelSide s 1) p.1 ⊆ A ∧ cubeSites L (levelSide s 1) p.2 ⊆ A ∧
        gridNeighbor p.1 p.2 ∧ leafCubeKind hk0 lam p.1 = .e ∧ leafCubeKind hk0 lam p.2 = .h :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      hq₁A, hq₂A, hnbr, h1, h2⟩
  have hc := Finset.one_le_card.mpr ⟨(q₁, q₂), hmem⟩
  omega

private lemma box_pay_ge_one {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk0 : 0 < k) (lam : Leaf d s k L) (A : Finset (Torus d L))
    (m_box : ℕ) (hm_le : m_box ≤ L / levelSide s 1) (base : Fin d → ℕ)
    (hinA : ∀ r : Fin d → Fin m_box,
      cubeSites L (levelSide s 1) (subcubeEmb base r) ⊆ A)
    (r₁ r₂ : Fin d → Fin m_box)
    (h1 : leafCubeKind hk0 lam (subcubeEmb base r₁) ≠ .e)
    (h2 : leafCubeKind hk0 lam (subcubeEmb base r₂) ≠ .h) :
    1 ≤ payCountIn hk0 lam A := by
  letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
  suffices hmain : ∀ (n : ℕ) (r₁ r₂ : Fin d → Fin m_box),
      (∑ i : Fin d, ((r₁ i).val - (r₂ i).val : ℤ).natAbs) = n →
      leafCubeKind hk0 lam (subcubeEmb base r₁) ≠ .e →
      leafCubeKind hk0 lam (subcubeEmb base r₂) ≠ .h →
      1 ≤ payCountIn hk0 lam A from hmain _ r₁ r₂ rfl h1 h2
  intro n
  induction n with
  | zero =>
    intro r₁ r₂ hdist h1 h2
    have heq : r₁ = r₂ := by
      funext i
      have h0 : ((r₁ i).val - (r₂ i).val : ℤ).natAbs = 0 :=
        (Finset.sum_eq_zero_iff.mp hdist) i (Finset.mem_univ i)
      ext; omega
    subst heq
    cases hknd : leafCubeKind hk0 lam (subcubeEmb base r₁) with
    | e => exact absurd hknd h1
    | h => exact absurd hknd h2
    | n => exact payCountIn_ge_one_of_n hk0 lam A (subcubeEmb base r₁) (hinA r₁) hknd
  | succ n ih =>
    intro r₁ r₂ hdist h1 h2
    have hex : ∃ j : Fin d, (r₁ j).val ≠ (r₂ j).val := by
      by_contra hall
      push_neg at hall
      have h0 : (∑ i : Fin d, ((r₁ i).val - (r₂ i).val : ℤ).natAbs) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hall i]; simp
      omega
    rcases hex with ⟨j, hj⟩
    let stepVal : ℕ := if (r₁ j).val < (r₂ j).val then (r₁ j).val + 1 else (r₁ j).val - 1
    have hstep_lt : stepVal < m_box := by
      dsimp [stepVal]
      have := (r₁ j).isLt; have := (r₂ j).isLt
      split_ifs <;> omega
    let r' : Fin d → Fin m_box := Function.update r₁ j ⟨stepVal, hstep_lt⟩
    have hadj : cubeAdj r₁ r' := by
      refine ⟨j, fun i hi => by simp [r', Function.update_of_ne hi], ?_⟩
      simp only [r', Function.update_self, stepVal]
      split_ifs with hlt
      · left; rfl
      · right; omega
    have hnbr : gridNeighbor (subcubeEmb (M_grid := L / levelSide s 1) base r₁)
        (subcubeEmb base r') :=
      subcubeEmb_gridNeighbor_of_cubeAdj hm_le base hadj
    have hdist' : (∑ i : Fin d, ((r' i).val - (r₂ i).val : ℤ).natAbs) = n := by
      have h1_sum := Finset.add_sum_erase Finset.univ
        (fun i : Fin d => ((r₁ i).val - (r₂ i).val : ℤ).natAbs) (Finset.mem_univ j)
      have h2_sum := Finset.add_sum_erase Finset.univ
        (fun i : Fin d => ((r' i).val - (r₂ i).val : ℤ).natAbs) (Finset.mem_univ j)
      have herase : ∑ i ∈ Finset.univ.erase j, ((r' i).val - (r₂ i).val : ℤ).natAbs =
          ∑ i ∈ Finset.univ.erase j, ((r₁ i).val - (r₂ i).val : ℤ).natAbs := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [r', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have hj_dec : ((r' j).val - (r₂ j).val : ℤ).natAbs + 1 =
          ((r₁ j).val - (r₂ j).val : ℤ).natAbs := by
        simp only [r', Function.update_self, stepVal]
        split_ifs with hlt <;> omega
      omega
    cases hknd' : leafCubeKind hk0 lam (subcubeEmb base r') with
    | n => exact payCountIn_ge_one_of_n hk0 lam A (subcubeEmb base r') (hinA r') hknd'
    | h => exact ih r' r₂ hdist' (by rw [hknd']; decide) h2
    | e =>
      cases hknd1 : leafCubeKind hk0 lam (subcubeEmb base r₁) with
      | e => exact absurd hknd1 h1
      | n => exact payCountIn_ge_one_of_n hk0 lam A (subcubeEmb base r₁) (hinA r₁) hknd1
      | h =>
        exact payCountIn_ge_one_of_eh hk0 lam A (subcubeEmb base r') (subcubeEmb base r₁)
          (hinA r') (hinA r₁) (gridNeighbor_symm hnbr) hknd' hknd1

private lemma zmodDist_triangle {m : ℕ} [NeZero m] (a b c : ZMod m) :
    zmodDist a c ≤ zmodDist a b + zmodDist b c := by
  unfold zmodDist
  have hsum : ∀ x y : ZMod m, (x + y).val ≤ x.val + y.val := by
    intro x y
    by_cases hlt : x.val + y.val < m
    · have h1 : x + y = ((x.val + y.val : ℕ) : ZMod m) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [h1, zmod_val_natCast_of_lt hlt]
    · have := zmod_val_lt (x + y); omega
  have hle1 : (a - c).val ≤ (a - b).val + (b - c).val := by
    have : a - c = (a - b) + (b - c) := by abel
    rw [this]; exact hsum _ _
  have hle2 : (c - a).val ≤ (c - b).val + (b - a).val := by
    have : c - a = (c - b) + (b - a) := by abel
    rw [this]; exact hsum _ _
  have hle3 : (a - c).val ≤ (a - b).val + (c - b).val ∨ (c - a).val ≤ (a - b).val + (c - b).val := by
    have ha := zmod_val_lt (a - b)
    have hb := zmod_val_lt (c - b)
    by_cases h1 : (c - b).val ≤ (a - b).val
    · left
      have heq : a - c = ((a - b).val - (c - b).val : ℕ) := by
        rw [Nat.cast_sub h1, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; abel
      rw [heq, zmod_val_natCast_of_lt (by omega)]; omega
    · right
      have h2 : (a - b).val ≤ (c - b).val := by omega
      have heq : c - a = ((c - b).val - (a - b).val : ℕ) := by
        rw [Nat.cast_sub h2, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; abel
      rw [heq, zmod_val_natCast_of_lt (by omega)]; omega
  have hle4 : (a - c).val ≤ (b - a).val + (b - c).val ∨ (c - a).val ≤ (b - a).val + (b - c).val := by
    have ha := zmod_val_lt (b - a)
    have hb := zmod_val_lt (b - c)
    by_cases h1 : (b - a).val ≤ (b - c).val
    · left
      have heq : a - c = ((b - c).val - (b - a).val : ℕ) := by
        rw [Nat.cast_sub h1, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; abel
      rw [heq, zmod_val_natCast_of_lt (by omega)]; omega
    · right
      have h2 : (b - c).val ≤ (b - a).val := by omega
      have heq : c - a = ((b - a).val - (b - c).val : ℕ) := by
        rw [Nat.cast_sub h2, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; abel
      rw [heq, zmod_val_natCast_of_lt (by omega)]; omega
  omega

private lemma torusLinfDist_triangle {d m : ℕ} [NeZero m] (x y z : Torus d m) :
    torusLinfDist x z ≤ torusLinfDist x y + torusLinfDist y z := by
  unfold torusLinfDist
  rw [Finset.sup_le_iff]
  intro j _
  have h1 : zmodDist (x j) (y j) ≤ Finset.univ.sup fun i => zmodDist (x i) (y i) :=
    Finset.le_sup (f := fun i => zmodDist (x i) (y i)) (Finset.mem_univ j)
  have h2 : zmodDist (y j) (z j) ≤ Finset.univ.sup fun i => zmodDist (y i) (z i) :=
    Finset.le_sup (f := fun i => zmodDist (y i) (z i)) (Finset.mem_univ j)
  exact le_trans (zmodDist_triangle (x j) (y j) (z j)) (Nat.add_le_add h1 h2)

private lemma torusLinfDist_le_one_of_gridNeighbor {d m : ℕ} [NeZero m]
    {x y : Torus d m} (h : gridNeighbor x y) :
    torusLinfDist x y ≤ 1 := by
  unfold torusLinfDist
  rw [Finset.sup_le_iff]
  intro j _
  unfold zmodDist
  rcases h.2 j with heq | hplus | hminus
  · rw [heq, sub_self, ZMod.val_zero]; omega
  · have h1 : y j - x j = 1 := by rw [hplus]; abel
    rw [h1]
    have hval : (1 : ZMod m).val ≤ 1 := by
      by_cases hm1 : m = 1
      · have := zmod_val_lt (1 : ZMod m); omega
      · have hm2 : 1 < m := by have := Nat.pos_of_ne_zero (NeZero.ne m); omega
        have h1' : (1 : ZMod m) = ((1 : ℕ) : ZMod m) := by simp
        rw [h1', zmod_val_natCast_of_lt hm2]
    omega
  · have h1 : x j - y j = 1 := by rw [hminus]; abel
    rw [h1]
    have hval : (1 : ZMod m).val ≤ 1 := by
      by_cases hm1 : m = 1
      · have := zmod_val_lt (1 : ZMod m); omega
      · have hm2 : 1 < m := by have := Nat.pos_of_ne_zero (NeZero.ne m); omega
        have h1' : (1 : ZMod m) = ((1 : ℕ) : ZMod m) := by simp
        rw [h1', zmod_val_natCast_of_lt hm2]
    omega

private lemma zmod_div_nbr_of_dist_lt {M_grid m q : ℕ} [NeZero M_grid] [NeZero q]
    (hprod : M_grid = q * m) (hm : 0 < m) (a b : ZMod M_grid)
    (hdist : zmodDist a b < m) :
    let qa : ZMod q := ((a.val / m : ℕ) : ZMod q)
    let qb : ZMod q := ((b.val / m : ℕ) : ZMod q)
    qb = qa ∨ qb = qa + 1 ∨ qa = qb + 1 := by
  intro qa qb
  have ha_lt : a.val < q * m := hprod ▸ zmod_val_lt a
  have hb_lt : b.val < q * m := hprod ▸ zmod_val_lt b
  have hstep : ∀ x y : ZMod M_grid, (y - x).val < m →
      ((y.val / m : ℕ) : ZMod q) = ((x.val / m : ℕ) : ZMod q) ∨
      ((y.val / m : ℕ) : ZMod q) = ((x.val / m : ℕ) : ZMod q) + 1 := by
    intro x y hxy
    have hx_lt : x.val < q * m := hprod ▸ zmod_val_lt x
    have hy_lt : y.val < q * m := hprod ▸ zmod_val_lt y
    have hadd : y = ((x.val + (y - x).val : ℕ) : ZMod M_grid) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; abel
    by_cases hwrap : x.val + (y - x).val < M_grid
    · have hy_eq : y.val = x.val + (y - x).val := by
        conv_lhs => rw [hadd]
        exact zmod_val_natCast_of_lt hwrap
      have hdiv_ge : x.val / m ≤ y.val / m := Nat.div_le_div_right (by omega)
      have hdiv_le : y.val / m ≤ x.val / m + 1 := by
        have h1 : y.val < (x.val / m + 2) * m := by
          have := Nat.div_add_mod x.val m
          have := Nat.mod_lt x.val hm
          nlinarith
        have h2 := (Nat.div_lt_iff_lt_mul hm).mpr h1
        omega
      rcases Nat.eq_or_lt_of_le hdiv_ge with heq | hlt
      · left; rw [heq]
      · right; have heq : y.val / m = x.val / m + 1 := by omega
        rw [heq, Nat.cast_add, Nat.cast_one]
    · have hlt2 : x.val + (y - x).val - M_grid < M_grid := by
        have : x.val < M_grid := zmod_val_lt x
        have : (y - x).val < M_grid := zmod_val_lt (y - x)
        omega
      have hy_eq : y.val = x.val + (y - x).val - M_grid := by
        have hcast : ((x.val + (y - x).val - M_grid : ℕ) : ZMod M_grid) = y := by
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, sub_zero, ← hadd]
        conv_lhs => rw [← hcast]
        exact zmod_val_natCast_of_lt hlt2
      have hy_lt_m : y.val < m := by
        have : x.val < M_grid := zmod_val_lt x
        omega
      have hy_div0 : y.val / m = 0 := Nat.div_eq_of_lt hy_lt_m
      have hx_ge : (q - 1) * m ≤ x.val := by
        have hqpos : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
        have hqm : (q - 1) * m + m = q * m := by
          have := Nat.sub_add_cancel hqpos
          calc (q - 1) * m + m = (q - 1 + 1) * m := by ring
            _ = q * m := by rw [this]
        omega
      have hx_div : x.val / m = q - 1 := by
        have h1 : q - 1 ≤ x.val / m := (Nat.le_div_iff_mul_le hm).mpr hx_ge
        have h2 : x.val / m < q := (Nat.div_lt_iff_lt_mul hm).mpr hx_lt
        omega
      right
      rw [hy_div0, hx_div, Nat.cast_zero]
      have hqpos : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
      have hsum0 : ((q - 1 : ℕ) : ZMod q) + (1 : ZMod q) = (0 : ZMod q) := by
        calc ((q - 1 : ℕ) : ZMod q) + (1 : ZMod q)
            = ((q - 1 : ℕ) : ZMod q) + ((1 : ℕ) : ZMod q) := by simp
          _ = ((q - 1 + 1 : ℕ) : ZMod q) := by rw [← Nat.cast_add]
          _ = (q : ZMod q) := by rw [Nat.sub_add_cancel hqpos]
          _ = 0 := ZMod.natCast_self q
      exact hsum0.symm
  unfold zmodDist at hdist
  rcases min_lt_iff.mp hdist with h1 | h2
  · rcases hstep b a h1 with h | h
    · left; exact h.symm
    · right; right; exact h
  · rcases hstep a b h2 with h | h
    · left; exact h
    · right; left; exact h

private lemma step_no_partial_children {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hd : 1 ≤ d) (hs : 1 < s) (hdiv : levelSide s k ∣ L)
    (hk : 0 < k) (M : ℕ) (lbl : GridBlock d s k L → BlockLabel) :
    ∀ (t : ℕ) (P C : GridBlock d s k L),
      0 < P.1.val → C ∈ blockChildren P →
      C ∈ Nat.iterate (readingStep hk M lbl) t (initialRead hk) →
      blockChildren P ⊆ Nat.iterate (readingStep hk M lbl) t (initialRead hk) := by
  intro t
  induction t with
  | zero =>
    intro P C hP hC hmem
    simp only [Function.iterate_zero, id_eq, initialRead, Finset.mem_filter, Finset.mem_univ,
      true_and] at hmem
    unfold blockChildren at hC
    rw [dif_pos hP, Finset.mem_filter] at hC
    rcases hC.2 with ⟨hC1, _⟩
    have h1 : C.1.val = k - 1 := congrArg Fin.val hmem
    have h2 : C.1.val = P.1.val - 1 := congrArg Fin.val hC1
    have hlt := P.1.isLt
    omega
  | succ t ih =>
    intro P C hP hC hmem
    rw [iterate_succ_apply] at hmem ⊢
    rcases readingStep_cases hk M lbl (Nat.iterate (readingStep hk M lbl) t (initialRead hk)) with
      hfix | ⟨Q, _, hstep⟩
    · rw [hfix] at hmem ⊢
      exact ih P C hP hC hmem
    · rw [hstep] at hmem ⊢
      rcases Finset.mem_union.mp hmem with hprev | hnew
      · exact (ih P C hP hC hprev).trans Finset.subset_union_left
      · have hQ_pos : 0 < Q.1.val := by
          by_contra h0
          unfold blockChildren at hnew
          rw [dif_neg h0] at hnew
          simp at hnew
        have hP_eq : P = Q := by
          obtain ⟨hlt1, hp1⟩ := blockParent_of_mem_blockChildren hd hs hdiv hC
          obtain ⟨hlt2, hp2⟩ := blockParent_of_mem_blockChildren hd hs hdiv hnew
          exact hp1.symm.trans hp2
        subst hP_eq
        exact Finset.subset_union_right

private lemma exists_deep_ancestor_of_not_read_gen {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hs : 0 < s) (hdiv : levelSide s k ∣ L)
    (hk : 0 < k) (rd : Finset (GridBlock d s k L)) (lbl : GridBlock d s k L → BlockLabel)
    (hinit : initialRead hk ⊆ rd)
    (hno_r2 : ∀ B ∈ rd, 0 < B.1.val → ¬ isDeepBlock rd lbl B →
      ∀ C ∈ blockChildren B, C ∈ rd)
    (q : Torus d (L / levelSide s 1))
    (hq : (⟨⟨0, hk⟩, q⟩ : GridBlock d s k L) ∉ rd) :
    ∃ B : GridBlock d s k L,
      isDeepBlock rd lbl B ∧
      cubeSites L (levelSide s 1) q ⊆ blockSites B := by
  have hstep : ∀ (t m : ℕ) (hm : m < k), m + t = k - 1 →
      (∃ B : GridBlock d s k L,
        isDeepBlock rd lbl B ∧ cubeSites L (levelSide s 1) q ⊆ blockSites B) ∨
      ancestorAt q m hm ∈ rd := by
    intro t
    induction t with
    | zero =>
      intro m hm hmt
      right
      apply hinit
      simp only [initialRead, Finset.mem_filter, Finset.mem_univ, true_and]
      ext
      rw [ancestorAt_level]
      change m = k - 1
      omega
    | succ t ih =>
      intro m hm hmt
      have hm1 : m + 1 < k := by omega
      rcases ih (m + 1) hm1 (by omega) with hfound | hP_in
      · exact Or.inl hfound
      · by_cases hC_in : ancestorAt q m hm ∈ rd
        · exact Or.inr hC_in
        · left
          let P := ancestorAt q (m + 1) hm1
          refine ⟨P, ?_, cubeSites_subset_ancestorAt hs hdiv q (m + 1) hm1⟩
          by_contra hndeep
          have hP_pos : 0 < P.1.val := by
            change 0 < (ancestorAt q (m + 1) hm1).1.val
            rw [ancestorAt_level]; omega
          have hmem_ch : ancestorAt q m hm ∈ blockChildren P :=
            ancestorAt_mem_children hs hdiv q m hm1
          exact hC_in (hno_r2 P hP_in hP_pos hndeep _ hmem_ch)
  rcases hstep (k - 1) 0 hk (Nat.zero_add _) with hfound | h0_in
  · exact hfound
  · exact absurd h0_in hq

set_option maxHeartbeats 800000 in
private lemma lemma_5_1_part_b {d : ℕ} (hd : 2 ≤ d)
    {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1 / 16)
    (M s k L : ℕ) (hk : 2 ≤ k) [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hM : 20 ≤ M) (hs : M + 2 ≤ s) (hdiv : levelSide s k ∣ L) (hL : 3 * levelSide s k ≤ L)
    (W : Finset (Torus d L)) :
    let hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
    let lam := leafOf (s := s) hk0 M b W
    ∀ B' : GridBlock d s k L,
      0 < B'.1.val → (∀ C ∈ blockChildren B', C ∈ lam.read) →
      1 ≤ payCountIn (s := s) hk0 lam (blockNeighborhood B') := by
  dsimp only
  have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
  letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
  have hs_pos : 0 < s := by omega
  have hs1 : 1 < s := by omega
  set lbl := blockLabelOf b W
  set rd := runReading (s := s) hk0 M lbl
  set lam := leafOf (s := s) hk0 M b W
  have hkind_eq : leafCubeKind hk0 lam = cubeKindOf hk0 rd lbl := leafCubeKind_eq hk0 M b W
  intro B' hB'_pos hch_in
  haveI : NeZero (L / levelSide s (B'.1.val + 1)) := hgrid B'.1
  let ℓ := levelSide s (B'.1.val + 1)
  let m := ℓ / s
  have hs_eq : levelSide s 1 = s := rfl
  have hs_dvd_ℓ : s ∣ ℓ := by
    rw [← hs_eq]; exact levelSide_dvd_of_le s (le_refl 1) (by omega)
  have hm_mul : m * s = ℓ := Nat.div_mul_cancel hs_dvd_ℓ
  have hℓ_pos : 0 < ℓ := levelSide_pos hs_pos _
  have hm_ge_s : s ≤ m := by
    have h2_le : 2 ≤ B'.1.val + 1 := by omega
    have hℓ2_dvd : levelSide s 2 ∣ ℓ := levelSide_dvd_of_le s (by omega) h2_le
    have hℓ2_le : levelSide s 2 ≤ ℓ := Nat.le_of_dvd hℓ_pos hℓ2_dvd
    have hℓ2_eq : levelSide s 2 = s * s := by simp [levelSide, sq]
    rw [hℓ2_eq] at hℓ2_le
    exact (Nat.le_div_iff_mul_le hs_pos).mpr hℓ2_le
  have hm_pos : 0 < m := by omega
  have hℓ_dvd_k : ℓ ∣ levelSide s k := levelSide_dvd_of_le s (by omega) B'.1.isLt
  have hℓ_le_k : ℓ ≤ levelSide s k := Nat.le_of_dvd (levelSide_pos hs_pos k) hℓ_dvd_k
  have h3ℓ_le_L : 3 * ℓ ≤ L := le_trans (Nat.mul_le_mul_left 3 hℓ_le_k) hL
  have hℓ_dvd_L : ℓ ∣ L := dvd_trans hℓ_dvd_k hdiv
  have h3_le_Lℓ : 3 ≤ L / ℓ := (Nat.le_div_iff_mul_le hℓ_pos).mpr h3ℓ_le_L
  have hdiv_eq : L / s = (L / ℓ) * m := by
    have hL_eq : L = ((L / ℓ) * m) * s := by
      calc L = (L / ℓ) * ℓ := (Nat.div_mul_cancel hℓ_dvd_L).symm
        _ = (L / ℓ) * (m * s) := by rw [hm_mul]
        _ = ((L / ℓ) * m) * s := by ring
    conv_lhs => rw [hL_eq]
    exact Nat.mul_div_cancel _ hs_pos
  have h3m_le : 3 * m ≤ L / levelSide s 1 := by
    rw [hs_eq, hdiv_eq]
    exact Nat.mul_le_mul_right m h3_le_Lℓ
  -- Represent `blockNeighborhood B'` as a `(3 * m)` cube box
  let corner3 : Torus d (L / ℓ) := fun i => B'.2 i - 1
  let base3 : Fin d → ℕ := fun i => (corner3 i).val * m
  let emb3m : (Fin d → Fin (3 * m)) → Torus d (L / levelSide s 1) := subcubeEmb base3
  have hcast_corner3 : ∀ (δ : Fin d → Fin 3) (r : Fin d → Fin m),
      subcubeEmb (M_grid := L / levelSide s 1)
          (fun i => ((corner3 i + ((δ i).val : ZMod (L / ℓ))).val) * m) r =
        emb3m (fun i => ⟨(δ i).val * m + (r i).val, by
          have hδ : (δ i).val ≤ 2 := Nat.le_of_lt_succ (δ i).isLt
          have hr : (r i).val < m := (r i).isLt
          nlinarith⟩) := by
    intro δ r
    funext i
    dsimp [subcubeEmb, emb3m, base3]
    have h1 : (((corner3 i).val : ZMod (L / ℓ)) + ((δ i).val : ZMod (L / ℓ))) =
        corner3 i + ((δ i).val : ZMod (L / ℓ)) := by
      rw [zmod_natCast_val]
    by_cases hwrap : (corner3 i).val + (δ i).val < L / ℓ
    · have hval : (corner3 i + ((δ i).val : ZMod (L / ℓ))).val =
          (corner3 i).val + (δ i).val := by
        rw [← h1, ← Nat.cast_add, zmod_val_natCast_of_lt hwrap]
      rw [hval]
      have hnat : ((corner3 i).val + (δ i).val) * m + (r i).val =
          (corner3 i).val * m + ((δ i).val * m + (r i).val) := by ring
      rw [hnat]
    · have hlt_sum : (corner3 i).val + (δ i).val - L / ℓ < L / ℓ := by
        have := zmod_val_lt (corner3 i); have := (δ i).isLt; omega
      have hval : (corner3 i + ((δ i).val : ZMod (L / ℓ))).val =
          (corner3 i).val + (δ i).val - L / ℓ := by
        have hcast : (((corner3 i).val + (δ i).val - L / ℓ : ℕ) : ZMod (L / ℓ)) =
            corner3 i + ((δ i).val : ZMod (L / ℓ)) := by
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, sub_zero, Nat.cast_add, h1]
        rw [← hcast, zmod_val_natCast_of_lt hlt_sum]
      rw [hval]
      have hLs : (L / ℓ) * m = L / levelSide s 1 := by rw [hs_eq, hdiv_eq]
      have hnat : ((corner3 i).val + (δ i).val - L / ℓ) * m + (r i).val + L / levelSide s 1 =
          (corner3 i).val * m + ((δ i).val * m + (r i).val) := by
        rw [← hLs, Nat.sub_mul]
        have hge : L / ℓ * m ≤ ((corner3 i).val + (δ i).val) * m :=
          Nat.mul_le_mul_right m (by omega)
        have : ((corner3 i).val + (δ i).val) * m = (corner3 i).val * m + (δ i).val * m :=
          Nat.add_mul _ _ _
        omega
      rw [← hnat]
      rw [Nat.cast_add _ (L / levelSide s 1), ZMod.natCast_self, add_zero]
  have hnbr_iff_δ : ∀ c' : Torus d (L / ℓ),
      (c' = B'.2 ∨ gridNeighbor B'.2 c') ↔
      ∃ δ : Fin d → Fin 3, ∀ i : Fin d, c' i = corner3 i + ((δ i).val : ZMod (L / ℓ)) := by
    intro c'
    constructor
    · intro h
      have hcoord : ∀ i : Fin d, ∃ a : Fin 3, c' i = corner3 i + (a.val : ZMod (L / ℓ)) := by
        intro i
        have hi : c' i = B'.2 i ∨ c' i = B'.2 i + 1 ∨ B'.2 i = c' i + 1 := by
          rcases h with rfl | hgn
          · exact Or.inl rfl
          · exact hgn.2 i
        rcases hi with h0 | h1 | h2
        · refine ⟨⟨1, by omega⟩, ?_⟩; dsimp [corner3]; rw [h0]; push_cast; ring
        · refine ⟨⟨2, by omega⟩, ?_⟩; dsimp [corner3]; rw [h1]; push_cast; ring
        · refine ⟨⟨0, by omega⟩, ?_⟩; dsimp [corner3]; rw [h2]; simp
      choose δ hδ using hcoord
      exact ⟨δ, hδ⟩
    · rintro ⟨δ, hδ⟩
      by_cases heq : c' = B'.2
      · exact Or.inl heq
      · right
        refine ⟨Ne.symm heq, fun i => ?_⟩
        have hci := hδ i
        dsimp [corner3] at hci
        have hlt := (δ i).isLt
        interval_cases hdv : (δ i).val
        · right; right; rw [hci]; simp
        · left; rw [hci]; simp
        · right; left; rw [hci]; push_cast; ring
  have hin3B' : ∀ R : Fin d → Fin (3 * m),
      cubeSites L (levelSide s 1) (emb3m R) ⊆ blockNeighborhood B' := by
    intro R
    let δ : Fin d → Fin 3 := fun i => ⟨(R i).val / m, by
      rw [Nat.div_lt_iff_lt_mul hm_pos]; exact (R i).isLt⟩
    let r : Fin d → Fin m := fun i => ⟨(R i).val % m, Nat.mod_lt _ hm_pos⟩
    have hR_eq : (fun i => (⟨(δ i).val * m + (r i).val, by
        have hδ : (δ i).val ≤ 2 := Nat.le_of_lt_succ (δ i).isLt
        have hr : (r i).val < m := (r i).isLt
        nlinarith⟩ : Fin (3 * m))) = R := by
      funext i; ext; dsimp [δ, r]; rw [Nat.mul_comm]; exact Nat.div_add_mod (R i).val m
    let c' : Torus d (L / ℓ) := fun i => corner3 i + ((δ i).val : ZMod (L / ℓ))
    have hc'_nbr : c' = B'.2 ∨ gridNeighbor B'.2 c' := (hnbr_iff_δ c').mpr ⟨δ, fun _ => rfl⟩
    obtain ⟨_, _, hsub_c', _⟩ := block_subcubeEmb_spec hs_pos hdiv hk0 (⟨B'.1, c'⟩ : GridBlock d s k L)
    have hEq_emb : subcubeEmb (M_grid := L / levelSide s 1) (fun i => (c' i).val * m) r = emb3m R := by
      rw [hcast_corner3 δ r, hR_eq]
    intro x hx
    rw [← hEq_emb] at hx
    unfold blockNeighborhood
    exact Finset.mem_biUnion.mpr ⟨c', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'_nbr⟩, hsub_c' r hx⟩
  have hmem3B'_surj : ∀ q : Torus d (L / levelSide s 1),
      cubeSites L (levelSide s 1) q ⊆ blockNeighborhood B' →
      ∃ R : Fin d → Fin (3 * m), emb3m R = q := by
    intro q hq_sub
    have hℓ1_pos : 0 < levelSide s 1 := levelSide_pos hs_pos 1
    have hℓ1_dvd : levelSide s 1 ∣ L := dvd_trans (levelSide_dvd_of_le s (le_refl 1) hk0) hdiv
    obtain ⟨x, hx⟩ := cubeSites_nonempty hℓ1_pos hℓ1_dvd q
    have hx3 := hq_sub hx
    unfold blockNeighborhood at hx3
    rcases Finset.mem_biUnion.mp hx3 with ⟨c', hc'_mem, hx_c'⟩
    have hc'_nbr : c' = B'.2 ∨ gridNeighbor B'.2 c' := (Finset.mem_filter.mp hc'_mem).2
    have hq_in_c' : cubeSites L (levelSide s 1) q ⊆ blockSites (⟨B'.1, c'⟩ : GridBlock d s k L) := by
      rcases blockSites_nested_or_disjoint hs_pos (B₁ := (⟨⟨0, hk0⟩, q⟩ : GridBlock d s k L))
          (B₂ := (⟨B'.1, c'⟩ : GridBlock d s k L)) (Nat.zero_le _) with hsub | hdisj
      · exact hsub
      · exact absurd hx_c' (Finset.disjoint_left.mp hdisj hx)
    obtain ⟨_, _, _, himg_c'⟩ := block_subcubeEmb_spec hs_pos hdiv hk0 (⟨B'.1, c'⟩ : GridBlock d s k L)
    have hq_img : q ∈ (Finset.univ : Finset (Fin d → Fin m)).image
        (subcubeEmb (fun i => (c' i).val * m)) := by
      rw [himg_c']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_in_c'⟩
    rcases Finset.mem_image.mp hq_img with ⟨r, _, rfl⟩
    rcases (hnbr_iff_δ c').mp hc'_nbr with ⟨δ, hδ⟩
    have hc'_eq : c' = fun i => corner3 i + ((δ i).val : ZMod (L / ℓ)) := funext hδ
    rw [hc'_eq, hcast_corner3 δ r]
    exact ⟨_, rfl⟩
  -- Helper: from two cubes in `3B'` with kinds `≠ .e` and `≠ .h`, conclude `1 ≤ payCountIn (3B')`
  have hpay_of_two : ∀ q₁ q₂ : Torus d (L / levelSide s 1),
      cubeSites L (levelSide s 1) q₁ ⊆ blockNeighborhood B' →
      cubeSites L (levelSide s 1) q₂ ⊆ blockNeighborhood B' →
      leafCubeKind hk0 lam q₁ ≠ .e →
      leafCubeKind hk0 lam q₂ ≠ .h →
      1 ≤ payCountIn hk0 lam (blockNeighborhood B') := by
    intro q₁ q₂ h1A h2A h1k h2k
    obtain ⟨R₁, rfl⟩ := hmem3B'_surj q₁ h1A
    obtain ⟨R₂, rfl⟩ := hmem3B'_surj q₂ h2A
    exact box_pay_ge_one hk0 lam (blockNeighborhood B') (3 * m) h3m_le base3 hin3B' R₁ R₂ h1k h2k
  -- Helper: any read block `D` with `lbl D = .n` and `blockSites D ⊆ 3B'` gives `1 ≤ payCountIn (3B')`
  have hpay_of_n_block : ∀ D : GridBlock d s k L,
      D ∈ rd → lbl D = .n → blockSites D ⊆ blockNeighborhood B' →
      1 ≤ payCountIn hk0 lam (blockNeighborhood B') := by
    intro D hD_in hDn hD_sub
    obtain ⟨c_iso, hc_iso, h_iso⟩ := discrete_cube_rel_isoperimetry d hd
    have ha1 := lemma_5_1_part_a1 hd hc_iso h_iso hb0 hb1 M s k L hk hM hs hdiv hL W
      D hD_in (by dsimp [lam, leafOf]; rw [if_pos hD_in]; exact congrArg some hDn)
    have hD_pos : 0 < (payCountIn hk0 lam (blockSites D) : ℝ) := by
      have hc0 : 0 < (1 / 2 : ℝ) * min (1 / 4 : ℝ) (c_iso / (4 * (d : ℝ))) :=
        mul_pos (by norm_num) (lt_min (by norm_num) (div_pos hc_iso (by positivity)))
      have hgap : 0 < levelGap b (D.1.val + 1) := by
        unfold levelGap; split_ifs
        · exact hb0
        · exact mul_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _) hb0
      have hmD : 1 ≤ levelSide s (D.1.val + 1) / s := by
        have h1 : s ∣ levelSide s (D.1.val + 1) := by
          change levelSide s 1 ∣ levelSide s (D.1.val + 1)
          exact levelSide_dvd_of_le s (le_refl 1) (by omega)
        have h2 : s ≤ levelSide s (D.1.val + 1) :=
          Nat.le_of_dvd (levelSide_pos hs_pos _) h1
        exact (Nat.le_div_iff_mul_le hs_pos).mpr (by simpa using h2)
      have hpow : (0 : ℝ) < (((levelSide s (D.1.val + 1) / s : ℕ) : ℝ) ^ (d - 1)) := by
        positivity
      have hmul : 0 < ((1 / 2 : ℝ) * min (1 / 4 : ℝ) (c_iso / (4 * (d : ℝ)))) *
          levelGap b (D.1.val + 1) * (((levelSide s (D.1.val + 1) / s : ℕ) : ℝ) ^ (d - 1)) :=
        mul_pos (mul_pos hc0 hgap) hpow
      linarith
    have hD_ge1 : 1 ≤ payCountIn hk0 lam (blockSites D) := by
      have : (0 : ℕ) < payCountIn hk0 lam (blockSites D) := by exact_mod_cast hD_pos
      omega
    exact le_trans hD_ge1 (payCountIn_mono hk0 lam hD_sub)
  -- Find the first iteration `t` at which a child `C₀` of `B'` enters `rd_t`
  obtain ⟨C₀, hC₀⟩ := blockChildren_nonempty hs_pos hdiv B' hB'_pos
  have hC₀_not0 : C₀ ∉ initialRead hk0 := by
    simp only [initialRead, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold blockChildren at hC₀
    rw [dif_pos hB'_pos, Finset.mem_filter] at hC₀
    rcases hC₀.2 with ⟨hC1, _⟩
    intro hEq
    have h1 : C₀.1.val = k - 1 := congrArg Fin.val hEq
    have h2 : C₀.1.val = B'.1.val - 1 := congrArg Fin.val hC1
    have hlt := B'.1.isLt
    omega
  have hC₀_final : C₀ ∈ Nat.iterate (readingStep hk0 M lbl) (Fintype.card (GridBlock d s k L)) (initialRead hk0) :=
    hch_in C₀ hC₀
  have hex_t : ∃ t : ℕ, C₀ ∈ Nat.iterate (readingStep hk0 M lbl) t (initialRead hk0) :=
    ⟨_, hC₀_final⟩
  classical
  let t1 := Nat.find hex_t
  have ht1_in : C₀ ∈ Nat.iterate (readingStep hk0 M lbl) t1 (initialRead hk0) := Nat.find_spec hex_t
  have ht1_pos : 0 < t1 := by
    by_contra h0
    have ht0 : t1 = 0 := by omega
    rw [ht0] at ht1_in
    exact hC₀_not0 ht1_in
  let t := t1 - 1
  have ht_succ : t + 1 = t1 := by omega
  let rdt := Nat.iterate (readingStep hk0 M lbl) t (initialRead hk0)
  have hC₀_not_t : C₀ ∉ rdt := Nat.find_min hex_t (by omega : t < t1)
  have hC₀_in_succ : C₀ ∈ readingStep hk0 M lbl rdt := by
    rw [← iterate_succ_apply (readingStep hk0 M lbl) t (initialRead hk0), ht_succ]; exact ht1_in
  have hrdt_sub : rdt ⊆ rd := by
    have hmon : ∀ a b, a ≤ b →
        Nat.iterate (readingStep hk0 M lbl) a (initialRead hk0) ⊆
        Nat.iterate (readingStep hk0 M lbl) b (initialRead hk0) := by
      intro a b hab
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab
      clear hab
      induction r with
      | zero => exact Finset.Subset.refl _
      | succ r ihr =>
        rw [← Nat.add_assoc, iterate_succ_apply]
        exact Finset.Subset.trans ihr (readingStep_subset hk0 M lbl _)
    have ht_le : t ≤ Fintype.card (GridBlock d s k L) := by
      have := Nat.find_min' hex_t hC₀_final; omega
    exact hmon t _ ht_le
  -- No child of `B'` is in `rdt`
  have hno_ch_t : ∀ C ∈ blockChildren B', C ∉ rdt := by
    intro C hC hCin
    have hsub := step_no_partial_children (by omega) hs1 hdiv hk0 M lbl t B' C hB'_pos hC hCin
    exact hC₀_not_t (hsub hC₀)
  -- Unfold `readingStep hk0 M lbl rdt` into `(R2)` vs `(R3)`
  let p2 : GridBlock d s k L → Prop := fun B =>
    0 < B.1.val ∧ ¬ isDeepBlock rdt lbl B ∧ ∃ C ∈ blockChildren B, C ∉ rdt
  letI : DecidablePred p2 := Classical.decPred p2
  let r2Cands := rdt.filter p2
  by_cases h2 : r2Cands.Nonempty
  · -- Case (R2)
    have hstep : readingStep hk0 M lbl rdt = rdt ∪ blockChildren (pickFirstBlock r2Cands h2) := by
      unfold readingStep; dsimp only; exact dif_pos h2
    rw [hstep] at hC₀_in_succ
    have hC₀_chP : C₀ ∈ blockChildren (pickFirstBlock r2Cands h2) :=
      (Finset.mem_union.mp hC₀_in_succ).resolve_left hC₀_not_t
    have hP_mem := Finset.mem_filter.mp (pickFirstBlock_mem r2Cands h2)
    have hP_eq : pickFirstBlock r2Cands h2 = B' := by
      obtain ⟨_, hp1⟩ := blockParent_of_mem_blockChildren (by omega) hs1 hdiv hC₀_chP
      obtain ⟨_, hp2⟩ := blockParent_of_mem_blockChildren (by omega) hs1 hdiv hC₀
      exact hp1.symm.trans hp2
    have hB'_in_t : B' ∈ rdt := hP_eq ▸ hP_mem.1
    have hB'_ndeep : ¬ isDeepBlock rdt lbl B' := hP_eq ▸ hP_mem.2.2.1
    have hB'_in : B' ∈ rd := hrdt_sub hB'_in_t
    have hB'_sub_3B' : blockSites B' ⊆ blockNeighborhood B' := by
      intro x hx
      unfold blockNeighborhood
      exact Finset.mem_biUnion.mpr ⟨B'.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, hx⟩
    by_cases hBn : lbl B' = .n
    · exact hpay_of_n_block B' hB'_in hBn hB'_sub_3B'
    · have hBeh : lbl B' = .e ∨ lbl B' = .h := by
        cases hl : lbl B' with
        | e => exact Or.inl rfl
        | h => exact Or.inr rfl
        | n => exact absurd hl hBn
      -- Since `B'` is not deep at step `t`, it must have a read neighbor `B''` with different label
      have hex_nbr : ∃ c'' : Torus d (L / ℓ),
          gridNeighbor B'.2 c'' ∧ (⟨B'.1, c''⟩ : GridBlock d s k L) ∈ rdt ∧
            lbl ⟨B'.1, c''⟩ ≠ lbl B' := by
        by_contra hno
        push_neg at hno
        exact hB'_ndeep ⟨hB'_pos, hB'_in_t, hBeh, hno_ch_t, hno⟩
      rcases hex_nbr with ⟨c'', hgn, hB''_in_t, hlbl_ne⟩
      let B'' : GridBlock d s k L := ⟨B'.1, c''⟩
      have hB''_in : B'' ∈ rd := hrdt_sub hB''_in_t
      have hB''_sub_3B' : blockSites B'' ⊆ blockNeighborhood B' := by
        intro x hx
        unfold blockNeighborhood
        exact Finset.mem_biUnion.mpr ⟨c'', Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hgn⟩, hx⟩
      by_cases hB''n : lbl B'' = .n
      · exact hpay_of_n_block B'' hB''_in hB''n hB''_sub_3B'
      · have h51_1 := eq_5_1_not_all_opposite (by omega) hs1 hdiv hk0 hb0 hb1 M W B' hB'_in
        have h51_2 := eq_5_1_not_all_opposite (by omega) hs1 hdiv hk0 hb0 hb1 M W B'' hB''_in
        rw [← hkind_eq] at h51_1 h51_2
        rcases hBeh with he1 | hh1
        · have hh2 : lbl B'' = .h := by
            cases hl : lbl B'' with
            | e => exact absurd (hl.trans he1.symm) hlbl_ne
            | h => rfl
            | n => exact absurd hl hB''n
          obtain ⟨q₂, hq₂_sub, hq₂_ne⟩ := h51_1.1 he1
          obtain ⟨q₁, hq₁_sub, hq₁_ne⟩ := h51_2.2 hh2
          exact hpay_of_two q₁ q₂ (hq₁_sub.trans hB''_sub_3B') (hq₂_sub.trans hB'_sub_3B') hq₁_ne hq₂_ne
        · have he2 : lbl B'' = .e := by
            cases hl : lbl B'' with
            | e => rfl
            | h => exact absurd (hl.trans hh1.symm) hlbl_ne
            | n => exact absurd hl hB''n
          obtain ⟨q₁, hq₁_sub, hq₁_ne⟩ := h51_1.2 hh1
          obtain ⟨q₂, hq₂_sub, hq₂_ne⟩ := h51_2.1 he2
          exact hpay_of_two q₁ q₂ (hq₁_sub.trans hB'_sub_3B') (hq₂_sub.trans hB''_sub_3B') hq₁_ne hq₂_ne
  · -- Case (R3): `r2Cands = ∅` at step `t`
    let kindt := cubeKindOf hk0 rdt lbl
    let Ct := contourCubes kindt
    let p3 : GridBlock d s k L → Prop := fun B =>
      isDeepBlock rdt lbl B ∧
        ∃ q : Torus d (L / levelSide s 1),
          cubeSites L (levelSide s 1) q ⊆ blockSites B ∧
          ∃ q' ∈ Ct, torusLinfDist q q' ≤ M
    letI : DecidablePred p3 := Classical.decPred p3
    let r3Cands := rdt.filter p3
    have h3 : r3Cands.Nonempty := by
      by_contra h3n
      have hfix : readingStep hk0 M lbl rdt = rdt := by
        unfold readingStep; dsimp only; rw [dif_neg h2, dif_neg h3n]
      rw [hfix] at hC₀_in_succ
      exact hC₀_not_t hC₀_in_succ
    have hstep : readingStep hk0 M lbl rdt = rdt ∪ blockChildren (pickFirstBlock r3Cands h3) := by
      unfold readingStep; dsimp only; rw [dif_neg h2, dif_pos h3]
    rw [hstep] at hC₀_in_succ
    have hC₀_chP : C₀ ∈ blockChildren (pickFirstBlock r3Cands h3) :=
      (Finset.mem_union.mp hC₀_in_succ).resolve_left hC₀_not_t
    have hP_mem := Finset.mem_filter.mp (pickFirstBlock_mem r3Cands h3)
    have hP_pos : 0 < (pickFirstBlock r3Cands h3).1.val := hP_mem.2.1.1
    have hP_eq : pickFirstBlock r3Cands h3 = B' := by
      obtain ⟨_, hp1⟩ := blockParent_of_mem_blockChildren (by omega) hs1 hdiv hC₀_chP
      obtain ⟨_, hp2⟩ := blockParent_of_mem_blockChildren (by omega) hs1 hdiv hC₀
      exact hp1.symm.trans hp2
    have hB'_p3 : p3 B' := hP_eq ▸ hP_mem.2
    rcases hB'_p3.2 with ⟨q₀, hq₀_sub, q', hq'_Ct, hdist_q₀q'⟩
    -- At step `t`, `r2Cands = ∅` means every non-deep read block of level ≥ 2 has all children read
    have hno_r2_t : ∀ B ∈ rdt, 0 < B.1.val → ¬ isDeepBlock rdt lbl B →
        ∀ C ∈ blockChildren B, C ∈ rdt := by
      intro B hBin hBpos hndeep C hC
      by_contra hCn
      exact h2 ⟨B, Finset.mem_filter.mpr ⟨hBin, hBpos, hndeep, C, hC, hCn⟩⟩
    have hinit_sub_t : initialRead hk0 ⊆ rdt := by
      have hmon : ∀ a, initialRead hk0 ⊆ Nat.iterate (readingStep hk0 M lbl) a (initialRead hk0) := by
        intro a; induction a with
        | zero => exact Finset.Subset.refl _
        | succ a iha => rw [iterate_succ_apply]; exact Finset.Subset.trans iha (readingStep_subset hk0 M lbl _)
      exact hmon t
    have hPC_t : ParentClosed rdt := parentClosed_iterate (by omega) hs1 hdiv hk0 M lbl t
    -- Helper: any cube `q` at distance `≤ M + 1` from `q₀` lies in `blockSites ⟨B'.1, c_q⟩ ⊆ 3B'`
    have hcube_in_3B' : ∀ q : Torus d (L / levelSide s 1),
        torusLinfDist q₀ q ≤ M + 1 →
        ∃ c_q : Torus d (L / ℓ),
          (c_q = B'.2 ∨ gridNeighbor B'.2 c_q) ∧
          cubeSites L (levelSide s 1) q ⊆ blockSites (⟨B'.1, c_q⟩ : GridBlock d s k L) := by
      intro q hdist
      have hℓ1_pos : 0 < levelSide s 1 := levelSide_pos hs_pos 1
      have hℓ1_dvd : levelSide s 1 ∣ L := dvd_trans (levelSide_dvd_of_le s (le_refl 1) hk0) hdiv
      have hq₀_div : ∀ i : Fin d, ((q₀ i).val / m : ℕ) = (B'.2 i).val := by
        obtain ⟨x, hx⟩ := cubeSites_nonempty hℓ1_pos hℓ1_dvd q₀
        have hxB := hq₀_sub hx
        intro i
        have hxq := (Finset.mem_filter.mp hx).2 i
        have hxB' := (Finset.mem_filter.mp hxB).2 i
        rw [← hxq, hs_eq]
        have : (x i).val / s / m = (x i).val / ℓ := by
          rw [Nat.div_div_eq_div_mul, mul_comm s m, hm_mul]
        rw [this]; exact hxB'
      let c_q : Torus d (L / ℓ) := fun i => ((q i).val / m : ZMod (L / ℓ))
      have hc_nbr : c_q = B'.2 ∨ gridNeighbor B'.2 c_q := by
        by_cases heq : c_q = B'.2
        · exact Or.inl heq
        · right
          refine ⟨Ne.symm heq, fun i => ?_⟩
          have hdi : zmodDist (q₀ i) (q i) < m := by
            have h1 : zmodDist (q₀ i) (q i) ≤ torusLinfDist q₀ q :=
              Finset.le_sup (f := fun j => zmodDist (q₀ j) (q j)) (Finset.mem_univ i)
            omega
          have hprod : L / levelSide s 1 = (L / ℓ) * m := by rw [hs_eq, hdiv_eq]
          have hstep := zmod_div_nbr_of_dist_lt hprod hm_pos (q₀ i) (q i) hdi
          have hqa : ((q₀ i).val / m : ZMod (L / ℓ)) = B'.2 i := by
            rw [hq₀_div i, ZMod.natCast_zmod_val]
          simpa only [c_q, hqa] using hstep
      refine ⟨c_q, hc_nbr, ?_⟩
      intro x hx
      simp only [blockSites, cubeSites, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro i
      have hxi := hx i
      change (x i).val / s = (q i).val at hxi
      have hdiv_lt : (q i).val / m < L / ℓ := by
        have h1 : L / levelSide s 1 = (L / ℓ) * m := by change L / s = _; exact hdiv_eq
        have hlt : (q i).val < (L / ℓ) * m := h1 ▸ zmod_val_lt (q i)
        exact (Nat.div_lt_iff_lt_mul hm_pos).mpr hlt
      dsimp only [c_q]
      rw [zmod_val_natCast_of_lt hdiv_lt, ← hxi, Nat.div_div_eq_div_mul, mul_comm s m, hm_mul]
    -- Helper: any cube `q ∈ Ct` with `torusLinfDist q₀ q ≤ M + 1` and `kindt q = .e` (resp. `.h`)
    -- produces a cube `q* ⊆ 3B'` with `leafCubeKind hk0 lam q* ≠ .h` (resp. `≠ .e`)!
    have hex_witness : ∀ q : Torus d (L / levelSide s 1),
        q ∈ Ct → torusLinfDist q₀ q ≤ M + 1 →
        (kindt q = .e → ∃ q_w : Torus d (L / levelSide s 1),
          cubeSites L (levelSide s 1) q_w ⊆ blockNeighborhood B' ∧
          leafCubeKind hk0 lam q_w ≠ .h) ∧
        (kindt q = .h → ∃ q_w : Torus d (L / levelSide s 1),
          cubeSites L (levelSide s 1) q_w ⊆ blockNeighborhood B' ∧
          leafCubeKind hk0 lam q_w ≠ .e) := by
      intro q hqCt hdist_q
      obtain ⟨c_q, hc_q_nbr, hq_in_cq⟩ := hcube_in_3B' q hdist_q
      have hcq_sub_3B' : blockSites (⟨B'.1, c_q⟩ : GridBlock d s k L) ⊆ blockNeighborhood B' := by
        intro x hx
        unfold blockNeighborhood
        exact Finset.mem_biUnion.mpr ⟨c_q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_q_nbr⟩, hx⟩
      have hq_in_3B' : cubeSites L (levelSide s 1) q ⊆ blockNeighborhood B' :=
        hq_in_cq.trans hcq_sub_3B'
      let Q0 : GridBlock d s k L := ⟨⟨0, hk0⟩, q⟩
      by_cases hQ0_in : Q0 ∈ rdt
      · have hkindt_q : kindt q = lbl Q0 := by
          dsimp [kindt, cubeKindOf]; rw [if_pos hQ0_in]
        have hkindf_q : leafCubeKind hk0 lam q = lbl Q0 := by
          rw [hkind_eq]; dsimp [cubeKindOf]; rw [if_pos (hrdt_sub hQ0_in)]
        constructor
        · intro he; exact ⟨q, hq_in_3B', by rw [hkindf_q, ← hkindt_q, he]; decide⟩
        · intro hh; exact ⟨q, hq_in_3B', by rw [hkindf_q, ← hkindt_q, hh]; decide⟩
      · obtain ⟨D, hD_deep, hq_sub_D⟩ :=
          exists_deep_ancestor_of_not_read_gen hs_pos hdiv hk0 rdt lbl hinit_sub_t hno_r2_t q hQ0_in
        have hD_in_t : D ∈ rdt := hD_deep.2.1
        have hkindt_q : kindt q = lbl D :=
          cubeKindOf_eq_of_deep_of_parentClosed hs_pos hdiv hk0 hPC_t hD_deep hq_sub_D
        -- Since `q ∈ Ct` and `torusLinfDist q q = 0 ≤ M`, `D ∈ r3Cands`!
        have hD_r3 : D ∈ r3Cands := by
          refine Finset.mem_filter.mpr ⟨hD_in_t, hD_deep, q, hq_sub_D, q, hqCt, ?_⟩
          have h0 : torusLinfDist q q = 0 := by
            simp [torusLinfDist, zmodDist]
          omega
        have hD_lvl : D.1.val ≤ B'.1.val := by
          have hk_le := pickFirstBlock_min_key r3Cands h3 hD_r3
          rw [hP_eq] at hk_le
          exact blockKey_level_le hk_le
        have hD_sub_3B' : blockSites D ⊆ blockNeighborhood B' := by
          have hℓ1_pos : 0 < levelSide s 1 := levelSide_pos hs_pos 1
          have hℓ1_dvd : levelSide s 1 ∣ L := dvd_trans (levelSide_dvd_of_le s (le_refl 1) hk0) hdiv
          obtain ⟨x, hx⟩ := cubeSites_nonempty hℓ1_pos hℓ1_dvd q
          have hD_sub_cq : blockSites D ⊆ blockSites (⟨B'.1, c_q⟩ : GridBlock d s k L) := by
            rcases blockSites_nested_or_disjoint hs_pos hD_lvl (B₁ := D) (B₂ := ⟨B'.1, c_q⟩) with
              hsub | hdisj
            · exact hsub
            · exact absurd (hq_in_cq hx) (Finset.disjoint_left.mp hdisj (hq_sub_D hx))
          exact hD_sub_cq.trans hcq_sub_3B'
        have h51_D := eq_5_1_not_all_opposite (by omega) hs1 hdiv hk0 hb0 hb1 M W D (hrdt_sub hD_in_t)
        rw [← hkind_eq] at h51_D
        constructor
        · intro he
          rw [hkindt_q] at he
          obtain ⟨q_w, hqw_sub, hqw_ne⟩ := h51_D.1 he
          exact ⟨q_w, hqw_sub.trans hD_sub_3B', hqw_ne⟩
        · intro hh
          rw [hkindt_q] at hh
          obtain ⟨q_w, hqw_sub, hqw_ne⟩ := h51_D.2 hh
          exact ⟨q_w, hqw_sub.trans hD_sub_3B', hqw_ne⟩
    -- Inspect why `q' ∈ Ct`
    have hq'_spec := (Finset.mem_filter.mp hq'_Ct).2
    rcases hq'_spec with hqn | ⟨hqe, q'', hgn, hq''h⟩ | ⟨hqh, q'', hgn, hq''e⟩
    · -- `kindt q' = .n`: `q'` must already be read at step `t` with label `.n`
      let Q' : GridBlock d s k L := ⟨⟨0, hk0⟩, q'⟩
      have hQ'_in_t : Q' ∈ rdt := by
        by_contra hQ'_not
        obtain ⟨D, hD_deep, hq'_sub_D⟩ :=
          exists_deep_ancestor_of_not_read_gen hs_pos hdiv hk0 rdt lbl hinit_sub_t hno_r2_t q' hQ'_not
        have hkt : kindt q' = lbl D :=
          cubeKindOf_eq_of_deep_of_parentClosed hs_pos hdiv hk0 hPC_t hD_deep hq'_sub_D
        rw [hqn] at hkt
        rcases hD_deep.2.2.1 with he | hh
        · exact absurd (hkt.trans he) (by decide)
        · exact absurd (hkt.trans hh) (by decide)
      have hlbl_Q' : lbl Q' = .n := by
        have : kindt q' = lbl Q' := by dsimp [kindt, cubeKindOf]; rw [if_pos hQ'_in_t]
        rw [← this, hqn]
      have hkindf_q' : leafCubeKind hk0 lam q' = .n := by
        rw [hkind_eq]; dsimp [cubeKindOf]; rw [if_pos (hrdt_sub hQ'_in_t), hlbl_Q']
      obtain ⟨c_q, hc_q_nbr, hq'_in_cq⟩ := hcube_in_3B' q' (by omega)
      have hq'_in_3B' : cubeSites L (levelSide s 1) q' ⊆ blockNeighborhood B' := by
        intro x hx; unfold blockNeighborhood
        exact Finset.mem_biUnion.mpr ⟨c_q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_q_nbr⟩, hq'_in_cq hx⟩
      exact payCountIn_ge_one_of_n hk0 lam (blockNeighborhood B') q' hq'_in_3B' hkindf_q'
    · -- `kindt q' = .e` and `q''` is a neighbor with `kindt q'' = .h`
      have hq''_Ct : q'' ∈ Ct := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Or.inr (Or.inr ⟨hq''h, q', gridNeighbor_symm hgn, hqe⟩)⟩
      have hdist_q'' : torusLinfDist q₀ q'' ≤ M + 1 := by
        have h1 := torusLinfDist_triangle q₀ q' q''
        have h2 := torusLinfDist_le_one_of_gridNeighbor hgn
        omega
      obtain ⟨q₂, hq₂_sub, hq₂_ne⟩ := (hex_witness q' hq'_Ct (by omega)).1 hqe
      obtain ⟨q₁, hq₁_sub, hq₁_ne⟩ := (hex_witness q'' hq''_Ct hdist_q'').2 hq''h
      exact hpay_of_two q₁ q₂ hq₁_sub hq₂_sub hq₁_ne hq₂_ne
    · -- `kindt q' = .h` and `q''` is a neighbor with `kindt q'' = .e`
      have hq''_Ct : q'' ∈ Ct := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Or.inr (Or.inl ⟨hq''e, q', gridNeighbor_symm hgn, hqh⟩)⟩
      have hdist_q'' : torusLinfDist q₀ q'' ≤ M + 1 := by
        have h1 := torusLinfDist_triangle q₀ q' q''
        have h2 := torusLinfDist_le_one_of_gridNeighbor hgn
        omega
      obtain ⟨q₁, hq₁_sub, hq₁_ne⟩ := (hex_witness q' hq'_Ct (by omega)).2 hqh
      obtain ⟨q₂, hq₂_sub, hq₂_ne⟩ := (hex_witness q'' hq''_Ct hdist_q'').1 hq''e
      exact hpay_of_two q₁ q₂ hq₁_sub hq₂_sub hq₁_ne hq₂_ne

/-- **Lemma 5.1 (Contour payment: parts (a), (b), (c)).** For `d ≥ 2`, `0 < b ≤ 1/16`,
    `20 ≤ M`, `M + 2 ≤ s`, `k ≥ 2`, `L` a multiple of `ℓ_k` with `3 ℓ_k ≤ L`, every heavy
    configuration `W` with leaf `λ = leafOf W` satisfies parts (a), (b), and (c) of Lemma 5.1. -/
theorem lemma_5_1 (d : ℕ) (hd : 2 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (b : ℝ), 0 < b → b ≤ 1 / 16 →
        ∀ (M s k L : ℕ) (hk : 2 ≤ k) [NeZero L]
          [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))],
          20 ≤ M → M + 2 ≤ s → levelSide s k ∣ L → 3 * levelSide s k ≤ L →
          ∀ (W : Finset (Torus d L)),
            have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
            let lam := leafOf hk0 M b W
            letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
            (∀ B ∈ lam.read, lam.label B = some .n →
              c * levelGap b (B.1.val + 1) *
                  (((levelSide s (B.1.val + 1) / s : ℕ) : ℝ) ^ (d - 1)) ≤
                (payCountIn hk0 lam (blockSites B) : ℝ)) ∧
            (∀ (j : Fin k) (c₁ c₂ : Torus d (L / levelSide s (j.val + 1))),
              gridNeighbor c₁ c₂ →
              (⟨j, c₁⟩ : GridBlock d s k L) ∈ lam.read →
              (⟨j, c₂⟩ : GridBlock d s k L) ∈ lam.read →
              lam.label ⟨j, c₁⟩ = some .e →
              lam.label ⟨j, c₂⟩ = some .h →
              ∀ (corner : Torus d (L / levelSide s (j.val + 1))),
                let cube2d : Finset (Torus d (L / levelSide s (j.val + 1))) :=
                  (Finset.univ : Finset (Fin d → Fin 2)).image fun δ i =>
                    corner i + ((δ i).val : ZMod (L / levelSide s (j.val + 1)))
                c₁ ∈ cube2d → c₂ ∈ cube2d →
                let B0 : Finset (Torus d L) := cube2d.biUnion fun c' => blockSites ⟨j, c'⟩
                c * (((levelSide s (j.val + 1) / s : ℕ) : ℝ) ^ (d - 1)) ≤
                  (payCountIn hk0 lam B0 : ℝ)) ∧
            (∀ B' : GridBlock d s k L,
              0 < B'.1.val → (∀ C ∈ blockChildren B', C ∈ lam.read) →
              1 ≤ payCountIn hk0 lam (blockNeighborhood B')) ∧
            (∀ r : ℕ, 1 ≤ r →
              ((Finset.univ.filter fun q : Torus d (L / levelSide s 1) =>
                  contourDist (leafCubeKind hk0 lam) q ≤ (r : WithTop ℕ)).card : ℝ) ≤
                C * ((r : ℝ) ^ d) * (payCount hk0 lam : ℝ)) := by
  obtain ⟨c_iso, hc_iso, h_iso⟩ := discrete_cube_rel_isoperimetry d (by omega)
  let c : ℝ := (1 / 2 : ℝ) * min (1 / 4 : ℝ) (c_iso / (4 * (d : ℝ)))
  let C : ℝ := ((2 * 3 ^ d : ℕ) : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hc0_pos : 0 < min (1 / 4 : ℝ) (c_iso / (4 * (d : ℝ))) :=
    lt_min (by norm_num) (div_pos hc_iso (by positivity))
  have hc_pos : 0 < c := mul_pos (by norm_num) hc0_pos
  have hC_pos : 0 < C := by positivity
  refine ⟨c, C, hc_pos, hC_pos, ?_⟩
  intro b hb0 hb1 M s k L hk _ _ hM hs hdiv hL W
  refine ⟨lemma_5_1_part_a1 hd hc_iso h_iso hb0 hb1 M s k L hk hM hs hdiv hL W,
    lemma_5_1_part_a2 hd hc_iso h_iso hb0 hb1 M s k L hk hM hs hdiv hL W,
    lemma_5_1_part_b hd hb0 hb1 M s k L hk hM hs hdiv hL W,
    fun r hr => lemma_5_1_part_c (s := s) (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk)
      (leafOf (s := s) _ M b W) r hr⟩


-- BEGIN PROP 7.1
/-! ### Private helpers for Proposition 7.1 -/

private instance instFintypeBlockLabel : Fintype BlockLabel where
  elems := {.e, .h, .n}
  complete x := by cases x <;> simp

private lemma Leaf.ext {d s k L : ℕ} {lam₁ lam₂ : Leaf d s k L}
    (h1 : lam₁.read = lam₂.read) (h2 : lam₁.label = lam₂.label) : lam₁ = lam₂ := by
  cases lam₁; cases lam₂; simp only [Leaf.mk.injEq]; exact ⟨h1, h2⟩

private lemma gridNeighbor_symm_p71 {d m : ℕ} {c c' : Fin d → ZMod m}
    (h : gridNeighbor c c') : gridNeighbor c' c := by
  refine ⟨h.1.symm, fun j => ?_⟩
  rcases h.2 j with h1 | h2 | h3
  · exact Or.inl h1.symm
  · exact Or.inr (Or.inr h2)
  · exact Or.inr (Or.inl h3)

private lemma mul_add_div_of_lt_p71 {q ℓ r : ℕ} (hr : r < ℓ) : (q * ℓ + r) / ℓ = q := by
  have hpos : 0 < ℓ := Nat.zero_lt_of_lt hr
  have hcomm : q * ℓ + r = r + ℓ * q := by ring
  rw [hcomm, Nat.add_mul_div_left r q hpos, Nat.div_eq_of_lt hr, Nat.zero_add]

private lemma mul_add_mod_of_lt_p71 {q ℓ r : ℕ} (hr : r < ℓ) : (q * ℓ + r) % ℓ = r := by
  have hcomm : q * ℓ + r = r + ℓ * q := by ring
  rw [hcomm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

private lemma nodup_length_le_card {α : Type*} [DecidableEq α] :
    ∀ {l : List α} {S : Finset α}, l.Nodup → (∀ x ∈ l, x ∈ S) → l.length ≤ S.card
  | [], _, _, _ => Nat.zero_le _
  | a :: tl, S, hnd, hmem => by
      rw [List.nodup_cons] at hnd
      have ha : a ∈ S := hmem a (List.mem_cons.mpr (Or.inl rfl))
      have htl : ∀ x ∈ tl, x ∈ S.erase a := fun x hx =>
        Finset.mem_erase.mpr ⟨fun hxa => hnd.1 (hxa ▸ hx),
          hmem x (List.mem_cons.mpr (Or.inr hx))⟩
      have ih := nodup_length_le_card hnd.2 htl
      have hcard : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
      simp only [List.length_cons]
      omega

private lemma sum_card_filter_comm {α β : Type*}
    (S : Finset α) (T : Finset β) (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    (∑ a ∈ S, (T.filter (fun b => P a b)).card) =
      ∑ b ∈ T, (S.filter (fun a => P a b)).card := by
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

/-! #### Option-code counting -/

private lemma sum_option_blockLabel_weight (r : ℝ) :
    (∑ o : Option BlockLabel, if o = none then (1 : ℝ) else r) = 1 + 3 * r := by
  rw [Fintype.sum_option]
  have huniv : (Finset.univ : Finset BlockLabel) = {.e, .h, .n} := rfl
  rw [huniv]
  simp

private lemma prod_option_weight {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → Option BlockLabel) (r : ℝ) :
    (∏ x : α, if f x = none then (1 : ℝ) else r) =
      r ^ (Finset.univ.filter (fun x : α => f x ≠ none)).card := by
  rw [Finset.prod_ite]
  simp [Finset.prod_const_one, Finset.prod_const]

private lemma sum_all_option_codes {α : Type*} [Fintype α] [DecidableEq α] (r : ℝ) :
    (∑ f : α → Option BlockLabel,
      r ^ (Finset.univ.filter (fun x : α => f x ≠ none)).card) =
      (1 + 3 * r) ^ Fintype.card α := by
  simp_rw [← prod_option_weight]
  rw [← Fintype.prod_sum (fun (_ : α) (o : Option BlockLabel) =>
    if o = none then (1 : ℝ) else r)]
  simp_rw [sum_option_blockLabel_weight]
  rw [Finset.prod_const, Finset.card_univ]

private lemma card_validSubCodes_le {α : Type*} [Fintype α] [DecidableEq α]
    (K : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (((Finset.univ : Finset (α → Option BlockLabel)).filter (fun f =>
        (Finset.univ.filter (fun x : α => f x ≠ none)).card ≤ K)).card : ℝ) ≤
      Real.exp (t * (K : ℝ) + 3 * (Fintype.card α : ℝ) * Real.exp (-t)) := by
  let S := (Finset.univ : Finset (α → Option BlockLabel)).filter fun f =>
    (Finset.univ.filter (fun x : α => f x ≠ none)).card ≤ K
  have h1 : (S.card : ℝ) ≤ ∑ f ∈ S, Real.exp (t * (K : ℝ)) *
      (Real.exp (-t)) ^ (Finset.univ.filter (fun x : α => f x ≠ none)).card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun f hf => ?_
    simp only [Nat.cast_one]
    have hm : (Finset.univ.filter (fun x : α => f x ≠ none)).card ≤ K :=
      (Finset.mem_filter.mp hf).2
    have hm_real : ((Finset.univ.filter (fun x : α => f x ≠ none)).card : ℝ) ≤ (K : ℝ) :=
      Nat.cast_le.mpr hm
    have hnonneg : 0 ≤ t * ((K : ℝ) - ((Finset.univ.filter (fun x : α => f x ≠ none)).card : ℝ)) :=
      mul_nonneg ht (sub_nonneg.mpr hm_real)
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (t * ((K : ℝ) - ((Finset.univ.filter (fun x : α => f x ≠ none)).card : ℝ))) :=
          Real.exp_le_exp.mpr hnonneg
      _ = Real.exp (t * (K : ℝ) +
            ((Finset.univ.filter (fun x : α => f x ≠ none)).card : ℝ) * (-t)) := by
          congr 1; ring
      _ = Real.exp (t * (K : ℝ)) *
            (Real.exp (-t)) ^ (Finset.univ.filter (fun x : α => f x ≠ none)).card := by
          rw [Real.exp_add, Real.exp_nat_mul]
  have h2 : (∑ f ∈ S, Real.exp (t * (K : ℝ)) *
        (Real.exp (-t)) ^ (Finset.univ.filter (fun x : α => f x ≠ none)).card) ≤
      ∑ f : α → Option BlockLabel, Real.exp (t * (K : ℝ)) *
        (Real.exp (-t)) ^ (Finset.univ.filter (fun x : α => f x ≠ none)).card :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
  have h3 : (∑ f : α → Option BlockLabel, Real.exp (t * (K : ℝ)) *
        (Real.exp (-t)) ^ (Finset.univ.filter (fun x : α => f x ≠ none)).card) =
      Real.exp (t * (K : ℝ)) * (1 + 3 * Real.exp (-t)) ^ Fintype.card α := by
    rw [← Finset.mul_sum, sum_all_option_codes]
  have hbase : 1 + 3 * Real.exp (-t) ≤ Real.exp (3 * Real.exp (-t)) := by
    linarith [Real.add_one_le_exp (3 * Real.exp (-t))]
  have hpow : (1 + 3 * Real.exp (-t)) ^ Fintype.card α ≤
      (Real.exp (3 * Real.exp (-t))) ^ Fintype.card α :=
    pow_le_pow_left₀ (by positivity) hbase _
  calc (S.card : ℝ)
      ≤ Real.exp (t * (K : ℝ)) * (1 + 3 * Real.exp (-t)) ^ Fintype.card α := by
          linarith [h1, h2, h3]
    _ ≤ Real.exp (t * (K : ℝ)) * (Real.exp (3 * Real.exp (-t))) ^ Fintype.card α :=
          mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)
    _ = Real.exp (t * (K : ℝ) + 3 * (Fintype.card α : ℝ) * Real.exp (-t)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; ring

private lemma sum_nonempty_option_codes {α : Type*} [Fintype α] [DecidableEq α] (r : ℝ) :
    (∑ f ∈ (Finset.univ : Finset (α → Option BlockLabel)).filter (fun f =>
        (Finset.univ.filter (fun x : α => f x ≠ none)).Nonempty),
      r ^ (Finset.univ.filter (fun x : α => f x ≠ none)).card) =
      (1 + 3 * r) ^ Fintype.card α - 1 := by
  let f₀ : α → Option BlockLabel := fun _ => none
  have hEq : ((Finset.univ : Finset (α → Option BlockLabel)).filter fun f =>
      (Finset.univ.filter (fun x : α => f x ≠ none)).Nonempty) =
      Finset.univ.erase f₀ := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.Nonempty,
      Finset.mem_erase, ne_eq, funext_iff, f₀]
    push_neg
    simp
  rw [hEq]
  have htot := Finset.add_sum_erase (Finset.univ : Finset (α → Option BlockLabel))
    (fun f => r ^ (Finset.univ.filter (fun x : α => f x ≠ none)).card) (Finset.mem_univ f₀)
  rw [sum_all_option_codes] at htot
  have hf₀ : (Finset.univ.filter (fun x : α => f₀ x ≠ none)).card = 0 := by
    simp [f₀]
  rw [hf₀, pow_zero] at htot
  linarith

/-! #### Multiscale arithmetic (`levelSide`, `levelGap`, `levelThresh`) -/

private lemma levelSide_succ (s : ℕ) : ∀ j : ℕ, levelSide s (j + 1) = s ^ (2 ^ j)
  | 0 => by simp [levelSide]
  | j + 1 => by
      change (levelSide s (j + 1)) ^ 2 = s ^ (2 ^ (j + 1))
      rw [levelSide_succ s j, ← pow_mul, ← pow_succ]

private lemma levelSide_pos_p71 {s : ℕ} (hs : 0 < s) : ∀ n : ℕ, 0 < levelSide s n
  | 0 => hs
  | j + 1 => by rw [levelSide_succ]; exact pow_pos hs _

private lemma levelSide_dvd_levelSide (s : ℕ) {i j : ℕ} (hij : i ≤ j) :
    levelSide s (i + 1) ∣ levelSide s (j + 1) := by
  rw [levelSide_succ, levelSide_succ]
  exact pow_dvd_pow s (pow_le_pow_right' (by omega) hij)

private lemma s_dvd_levelSide (s j : ℕ) : s ∣ levelSide s (j + 1) := by
  simpa [levelSide] using levelSide_dvd_levelSide s (Nat.zero_le j)

private lemma levelSide_div_s {s : ℕ} (hs : 0 < s) (j : ℕ) :
    levelSide s (j + 1) / s = s ^ (2 ^ j - 1) := by
  rw [levelSide_succ]
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hsplit : 2 ^ j = (2 ^ j - 1) + 1 := (Nat.sub_add_cancel h1).symm
  conv_lhs => rw [hsplit, pow_succ]
  exact Nat.mul_div_cancel _ hs

private lemma levelSide_dvd_L {s k L : ℕ} (hk : 2 ≤ k) (hdiv : levelSide s k ∣ L) (j : Fin k) :
    levelSide s (j.val + 1) ∣ L := by
  have hk_eq : k = (k - 1) + 1 := by omega
  have hj_le : j.val ≤ k - 1 := by omega
  have hdvd1 : levelSide s (j.val + 1) ∣ levelSide s ((k - 1) + 1) :=
    levelSide_dvd_levelSide s hj_le
  rw [← hk_eq] at hdvd1
  exact dvd_trans hdvd1 hdiv

private lemma levelGap_succ (b : ℝ) : ∀ j : ℕ, levelGap b (j + 1) = b / ((2 : ℝ) ^ j)
  | 0 => by simp [levelGap]
  | m + 1 => by
      unfold levelGap
      have hnot : ¬ (m + 1 + 1 ≤ 1) := by omega
      rw [if_neg hnot]
      have hz : (1 : ℤ) - ((m + 1 + 1 : ℕ) : ℤ) = -(((m + 1 : ℕ) : ℤ)) := by
        push_cast; ring
      rw [hz, zpow_neg, zpow_natCast, div_eq_inv_mul]

private lemma levelGap_pos {b : ℝ} (hb0 : 0 < b) (j : ℕ) : 0 < levelGap b (j + 1) := by
  rw [levelGap_succ]; positivity

private lemma levelGap_le_one {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1 / 16) (j : ℕ) :
    levelGap b (j + 1) ≤ 1 := by
  rw [levelGap_succ]
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hdiv : b / (2 : ℝ) ^ j ≤ b / 1 :=
    div_le_div_of_nonneg_left hb0.le zero_lt_one hpow
  linarith

private lemma levelThresh_succ (b : ℝ) (j : ℕ) :
    levelThresh b (j + 1) = (2 - ((2 : ℝ) ^ j)⁻¹) * b := by
  unfold levelThresh
  have hz : (1 : ℤ) - ((j + 1 : ℕ) : ℤ) = -((j : ℤ)) := by push_cast; ring
  rw [hz, zpow_neg, zpow_natCast]

private lemma levelThresh_mono_p71 {b : ℝ} (hb0 : 0 < b) {i j : ℕ} (hij : i ≤ j) :
    levelThresh b (i + 1) ≤ levelThresh b (j + 1) := by
  rw [levelThresh_succ, levelThresh_succ]
  have hpow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hij
  have hinv : ((2 : ℝ) ^ j)⁻¹ ≤ ((2 : ℝ) ^ i)⁻¹ :=
    inv_anti₀ (by positivity) hpow
  nlinarith

private lemma levelThresh_lt_half {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1 / 16) (j : ℕ) :
    levelThresh b (j + 1) < 1 / 2 := by
  rw [levelThresh_succ]
  have hinv : 0 < ((2 : ℝ) ^ j)⁻¹ := by positivity
  nlinarith

/-! #### Series constants and analytic bounds -/

private lemma le_two_pow_sub_one : ∀ j : ℕ, j ≤ 2 ^ j - 1
  | 0 => by simp
  | j + 1 => by
      have ih := le_two_pow_sub_one j
      have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      rw [pow_succ]
      omega

private noncomputable def cBad (d : ℕ) (b : ℝ) (s : ℕ) (c_51 : ℝ) (j : ℕ) : ℝ :=
  ((3 : ℝ) ^ d) /
    (c_51 * levelGap b (j + 1) * (((levelSide s (j + 1) / s : ℕ) : ℝ) ^ (d - 1)))

private lemma cBad_pos {d s : ℕ} {b c_51 : ℝ} (hb0 : 0 < b) (hs : 0 < s) (hc51 : 0 < c_51)
    (j : ℕ) : 0 < cBad d b s c_51 j := by
  unfold cBad
  have hgap : 0 < levelGap b (j + 1) := levelGap_pos hb0 j
  have hdiv : 0 < levelSide s (j + 1) / s := by
    rw [levelSide_div_s hs]; exact pow_pos hs _
  have hdiv_real : (0 : ℝ) < ((levelSide s (j + 1) / s : ℕ) : ℝ) := Nat.cast_pos.mpr hdiv
  positivity

private lemma cBad_eq {d s : ℕ} {b c_51 : ℝ} (hs : 0 < s) (j : ℕ) :
    cBad d b s c_51 j =
      ((3 : ℝ) ^ d * (2 : ℝ) ^ j) /
        (c_51 * b * ((s : ℝ) ^ (2 ^ j - 1)) ^ (d - 1)) := by
  unfold cBad
  rw [levelGap_succ, levelSide_div_s hs, Nat.cast_pow]
  have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
  field_simp [h2]

private lemma cBad_denom_lower {d s : ℕ} (hd : 2 ≤ d) (hs16 : 16 ≤ s) (j : ℕ) :
    (16 : ℝ) ^ j ≤ ((s : ℝ) ^ (2 ^ j - 1)) ^ (d - 1) := by
  have hs_real : (16 : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs16
  have h1 : (16 : ℝ) ^ j ≤ (16 : ℝ) ^ (2 ^ j - 1) :=
    pow_le_pow_right₀ (by norm_num) (le_two_pow_sub_one j)
  have h2 : (16 : ℝ) ^ (2 ^ j - 1) ≤ (s : ℝ) ^ (2 ^ j - 1) :=
    pow_le_pow_left₀ (by norm_num) hs_real _
  have hs1 : (1 : ℝ) ≤ (s : ℝ) ^ (2 ^ j - 1) :=
    one_le_pow₀ (by linarith)
  have hd1 : 1 ≤ d - 1 := by omega
  have h3 : (s : ℝ) ^ (2 ^ j - 1) ≤ ((s : ℝ) ^ (2 ^ j - 1)) ^ (d - 1) := by
    simpa using pow_le_pow_right₀ hs1 hd1
  exact h1.trans (h2.trans h3)

private lemma cBad_le {d s : ℕ} {b c_51 : ℝ} (hd : 2 ≤ d) (hb0 : 0 < b)
    (hs16 : 16 ≤ s) (hc51 : 0 < c_51) (j : ℕ) :
    cBad d b s c_51 j ≤ ((3 : ℝ) ^ d / (c_51 * b)) * ((1 / 8 : ℝ) ^ j) := by
  have hs0 : 0 < s := by omega
  rw [cBad_eq hs0]
  have hden := cBad_denom_lower (d := d) (s := s) hd hs16 j
  have hcb : 0 < c_51 * b := mul_pos hc51 hb0
  have hle : ((3 : ℝ) ^ d * (2 : ℝ) ^ j) / (c_51 * b * ((s : ℝ) ^ (2 ^ j - 1)) ^ (d - 1)) ≤
      ((3 : ℝ) ^ d * (2 : ℝ) ^ j) / (c_51 * b * (16 : ℝ) ^ j) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hden hcb.le)
  refine hle.trans_eq ?_
  rw [show ((3 : ℝ) ^ d * (2 : ℝ) ^ j) / (c_51 * b * (16 : ℝ) ^ j) =
      ((3 : ℝ) ^ d / (c_51 * b)) * ((2 : ℝ) ^ j / (16 : ℝ) ^ j) by ring]
  rw [← div_pow]
  norm_num

private lemma cBad_mul_two_pow_le {d s : ℕ} {b c_51 : ℝ} (hd : 2 ≤ d) (hb0 : 0 < b)
    (hs16 : 16 ≤ s) (hc51 : 0 < c_51) (j : ℕ) :
    cBad d b s c_51 j * (2 : ℝ) ^ j ≤ ((3 : ℝ) ^ d / (c_51 * b)) * ((1 / 4 : ℝ) ^ j) := by
  have h := mul_le_mul_of_nonneg_right (cBad_le hd hb0 hs16 hc51 j)
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j)
  refine h.trans_eq ?_
  rw [mul_assoc, ← mul_pow]
  norm_num

private def mSize (d s j : ℕ) : ℕ :=
  3 ^ d * (levelSide s (j + 1)) ^ d

private noncomputable def aTerm (d : ℕ) (b : ℝ) (s : ℕ) (c_51 : ℝ) (j : ℕ) : ℝ :=
  (Real.log (1 + 3 * (mSize d s j : ℝ) / cBad d b s c_51 j) + 1) * cBad d b s c_51 j

private lemma subCode_card_exp_le_aTerm {α : Type*} [Fintype α] [DecidableEq α]
    {d s : ℕ} {b c_51 : ℝ} (hb0 : 0 < b) (hs0 : 0 < s) (hc51 : 0 < c_51)
    (j n : ℕ) (hcard : Fintype.card α = mSize d s j * n) :
    (((Finset.univ : Finset (α → Option BlockLabel)).filter (fun f =>
        (Finset.univ.filter (fun x : α => f x ≠ none)).card ≤
          ⌊cBad d b s c_51 j * (n : ℝ)⌋₊)).card : ℝ) ≤
      Real.exp (aTerm d b s c_51 j * (n : ℝ)) := by
  have hcpos : 0 < cBad d b s c_51 j := cBad_pos hb0 hs0 hc51 j
  have hmpos : 0 < mSize d s j := by
    unfold mSize
    exact Nat.mul_pos (pow_pos (by omega) _) (pow_pos (levelSide_pos_p71 hs0 _) _)
  have hm_real : (0 : ℝ) < (mSize d s j : ℝ) := Nat.cast_pos.mpr hmpos
  let X : ℝ := 3 * (mSize d s j : ℝ) / cBad d b s c_51 j
  have hXpos : 0 < X := by positivity
  let t : ℝ := Real.log (1 + X)
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  have hbase := card_validSubCodes_le (α := α) (⌊cBad d b s c_51 j * (n : ℝ)⌋₊) ht
  refine hbase.trans (Real.exp_le_exp.mpr ?_)
  have hK : ((⌊cBad d b s c_51 j * (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ cBad d b s c_51 j * (n : ℝ) :=
    Nat.floor_le (by positivity)
  have hexp_neg : Real.exp (-t) = (1 + X)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (by linarith)]
  have hinv_le : (1 + X)⁻¹ ≤ X⁻¹ :=
    inv_anti₀ hXpos (by linarith)
  have hXinv : 3 * (mSize d s j : ℝ) * X⁻¹ = cBad d b s c_51 j := by
    dsimp [X]
    have hm_ne : (mSize d s j : ℝ) ≠ 0 := hm_real.ne'
    have hc_ne : cBad d b s c_51 j ≠ 0 := hcpos.ne'
    field_simp [hm_ne, hc_ne]
  have hterm2 : 3 * (Fintype.card α : ℝ) * Real.exp (-t) ≤ cBad d b s c_51 j * (n : ℝ) := by
    rw [hcard, Nat.cast_mul, hexp_neg]
    calc 3 * ((mSize d s j : ℝ) * (n : ℝ)) * (1 + X)⁻¹
        = (3 * (mSize d s j : ℝ) * (1 + X)⁻¹) * (n : ℝ) := by ring
      _ ≤ (3 * (mSize d s j : ℝ) * X⁻¹) * (n : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)
          exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = cBad d b s c_51 j * (n : ℝ) := by rw [hXinv]
  have hterm1 : t * ((⌊cBad d b s c_51 j * (n : ℝ)⌋₊ : ℕ) : ℝ) ≤
      t * (cBad d b s c_51 j * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hK ht
  unfold aTerm
  change t * ((⌊cBad d b s c_51 j * (n : ℝ)⌋₊ : ℕ) : ℝ) +
      3 * (Fintype.card α : ℝ) * Real.exp (-t) ≤
    (t + 1) * cBad d b s c_51 j * (n : ℝ)
  linarith

private lemma aTerm_le {d s : ℕ} {b c_51 : ℝ} (hd : 2 ≤ d) (hb0 : 0 < b)
    (hs16 : 16 ≤ s) (hc51 : 0 < c_51) (j : ℕ) :
    aTerm d b s c_51 j ≤
      ((1 + Real.log (1 + 3 * c_51 * b) + 2 * (d : ℝ) * Real.log (s : ℝ)) *
        ((3 : ℝ) ^ d / (c_51 * b))) * ((1 / 4 : ℝ) ^ j) := by
  have hs0 : 0 < s := by omega
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hcpos : 0 < cBad d b s c_51 j := cBad_pos hb0 hs0 hc51 j
  have hrat : 3 * (mSize d s j : ℝ) / cBad d b s c_51 j ≤
      (3 * c_51 * b) * (s : ℝ) ^ (2 * d * 2 ^ j) := by
    rw [cBad_eq hs0]
    unfold mSize
    rw [levelSide_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
      ← pow_mul, ← pow_mul]
    have h3d : (3 : ℝ) ^ d ≠ 0 := by positivity
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have h2j_one : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have h_eq : 3 * ((3 : ℝ) ^ d * (s : ℝ) ^ (2 ^ j * d)) /
        (((3 : ℝ) ^ d * (2 : ℝ) ^ j) /
          (c_51 * b * (s : ℝ) ^ ((2 ^ j - 1) * (d - 1)))) =
        ((3 * c_51 * b) / (2 : ℝ) ^ j) *
          ((s : ℝ) ^ (2 ^ j * d + (2 ^ j - 1) * (d - 1))) := by
      rw [pow_add]
      field_simp [h3d, h2j_pos.ne']
    push_cast
    rw [h_eq]
    have hcoef : (3 * c_51 * b) / (2 : ℝ) ^ j ≤ 3 * c_51 * b := by
      simpa using div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 3 * c_51 * b)
        zero_lt_one h2j_one
    have hexp_le : 2 ^ j * d + (2 ^ j - 1) * (d - 1) ≤ 2 * d * 2 ^ j := by
      have hsub : (2 ^ j - 1) * (d - 1) ≤ 2 ^ j * d :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      linarith
    have hspow : (s : ℝ) ^ (2 ^ j * d + (2 ^ j - 1) * (d - 1)) ≤
        (s : ℝ) ^ (2 * d * 2 ^ j) :=
      pow_le_pow_right₀ hs1 hexp_le
    exact mul_le_mul hcoef hspow (by positivity) (by positivity)
  have hspow_one : (1 : ℝ) ≤ (s : ℝ) ^ (2 * d * 2 ^ j) := one_le_pow₀ hs1
  have harg_le : 1 + 3 * (mSize d s j : ℝ) / cBad d b s c_51 j ≤
      (1 + 3 * c_51 * b) * (s : ℝ) ^ (2 * d * 2 ^ j) := by
    nlinarith
  have harg_pos : 0 < 1 + 3 * (mSize d s j : ℝ) / cBad d b s c_51 j := by positivity
  have hlog_le : Real.log (1 + 3 * (mSize d s j : ℝ) / cBad d b s c_51 j) + 1 ≤
      (1 + Real.log (1 + 3 * c_51 * b) + 2 * (d : ℝ) * Real.log (s : ℝ)) * (2 : ℝ) ^ j := by
    have hl1 : Real.log (1 + 3 * (mSize d s j : ℝ) / cBad d b s c_51 j) ≤
        Real.log ((1 + 3 * c_51 * b) * (s : ℝ) ^ (2 * d * 2 ^ j)) :=
      Real.log_le_log harg_pos harg_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl1
    push_cast at hl1
    have h2j_one : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hlog1_nn : 0 ≤ Real.log (1 + 3 * c_51 * b) :=
      Real.log_nonneg (by linarith [ mul_pos hc51 hb0 ])
    have hlogs_nn : 0 ≤ Real.log (s : ℝ) := Real.log_nonneg hs1
    nlinarith
  unfold aTerm
  have hmul1 : (Real.log (1 + 3 * (mSize d s j : ℝ) / cBad d b s c_51 j) + 1) *
        cBad d b s c_51 j ≤
      ((1 + Real.log (1 + 3 * c_51 * b) + 2 * (d : ℝ) * Real.log (s : ℝ)) * (2 : ℝ) ^ j) *
        cBad d b s c_51 j :=
    mul_le_mul_of_nonneg_right hlog_le hcpos.le
  have hL_nn : 0 ≤ 1 + Real.log (1 + 3 * c_51 * b) + 2 * (d : ℝ) * Real.log (s : ℝ) := by
    have h1 : 0 ≤ Real.log (1 + 3 * c_51 * b) :=
      Real.log_nonneg (by linarith [mul_pos hc51 hb0])
    have h2 : 0 ≤ Real.log (s : ℝ) := Real.log_nonneg hs1
    positivity
  calc (Real.log (1 + 3 * (mSize d s j : ℝ) / cBad d b s c_51 j) + 1) * cBad d b s c_51 j
      ≤ (1 + Real.log (1 + 3 * c_51 * b) + 2 * (d : ℝ) * Real.log (s : ℝ)) *
          (cBad d b s c_51 j * (2 : ℝ) ^ j) := by linarith
    _ ≤ (1 + Real.log (1 + 3 * c_51 * b) + 2 * (d : ℝ) * Real.log (s : ℝ)) *
          (((3 : ℝ) ^ d / (c_51 * b)) * ((1 / 4 : ℝ) ^ j)) :=
          mul_le_mul_of_nonneg_left (cBad_mul_two_pow_le hd hb0 hs16 hc51 j) hL_nn
    _ = ((1 + Real.log (1 + 3 * c_51 * b) + 2 * (d : ℝ) * Real.log (s : ℝ)) *
          ((3 : ℝ) ^ d / (c_51 * b))) * ((1 / 4 : ℝ) ^ j) := by ring

private lemma sum_quarter_pow_eq :
    ∀ m : ℕ, (∑ j ∈ Finset.range m, (1 / 4 : ℝ) ^ j) = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ m)
  | 0 => by norm_num
  | m + 1 => by
      rw [Finset.sum_range_succ, sum_quarter_pow_eq m, pow_succ]
      ring

private lemma sum_quarter_pow_le (m : ℕ) :
    (∑ j ∈ Finset.range m, (1 / 4 : ℝ) ^ j) ≤ 2 := by
  rw [sum_quarter_pow_eq]
  have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ m := by positivity
  linarith

private lemma sum_half_pow_Icc_eq :
    ∀ m : ℕ, (∑ n ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ n) = 1 - (1 / 2 : ℝ) ^ m
  | 0 => by simp
  | m + 1 => by
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hIcc, Finset.sum_insert hnot, sum_half_pow_Icc_eq m, pow_succ]
      ring

private lemma sum_half_pow_Icc_le (m : ℕ) :
    (∑ n ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ n) ≤ 1 := by
  rw [sum_half_pow_Icc_eq]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
  linarith

private lemma exp_neg_one_le_half : Real.exp (-1) ≤ 1 / 2 := by
  rw [Real.exp_neg]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp 1]
  have hinv : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) h2
  linarith

/-! #### `payCountIn` overlap bound and Step 1 (bad blocks and split blocks) -/

private lemma payCountIn_mono_p71 {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) (lam : Leaf d s k L) {A₁ A₂ : Finset (Torus d L)} (hA : A₁ ⊆ A₂) :
    payCountIn hk lam A₁ ≤ payCountIn hk lam A₂ := by
  unfold payCountIn
  dsimp only
  refine Nat.add_le_add (Finset.card_le_card fun q hq => ?_)
    (Finset.card_le_card fun p hp => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact ⟨hq.1.trans hA, hq.2⟩
  · simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1.trans hA, hp.2.2.1.trans hA, hp.2.2.2⟩

private lemma cubeSites_nonempty_p71 {d L ℓ : ℕ} [NeZero L] [NeZero (L / ℓ)]
    (hℓ : 0 < ℓ) (hdiv : ℓ ∣ L) (q : Torus d (L / ℓ)) :
    (cubeSites L ℓ q).Nonempty := by
  let x : Torus d L := fun i => (((q i).val * ℓ : ℕ) : ZMod L)
  refine ⟨x, ?_⟩
  simp only [cubeSites, Finset.mem_filter, Finset.mem_univ, true_and]
  intro i
  have hlt : (q i).val * ℓ < L := by
    have hq : (q i).val < L / ℓ := ZMod.val_lt (q i)
    calc (q i).val * ℓ < (L / ℓ) * ℓ := Nat.mul_lt_mul_of_pos_right hq hℓ
      _ = L := Nat.div_mul_cancel hdiv
  dsimp [x]
  rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ hℓ]

private lemma card_filter_blockNeighborhood_le {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 2 ≤ k) (hs0 : 0 < s) (hdiv : levelSide s k ∣ L)
    (j : Fin k) (S : Finset (Torus d (L / levelSide s (j.val + 1))))
    (q : Torus d (L / levelSide s 1)) :
    (S.filter fun c =>
      cubeSites L (levelSide s 1) q ⊆
        blockNeighborhood (⟨j, c⟩ : GridBlock d s k L)).card ≤ 3 ^ d := by
  have hk0 : 0 < k := by omega
  letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
  have hs_dvd : levelSide s 1 ∣ L := levelSide_dvd_L hk hdiv ⟨0, hk0⟩
  rcases cubeSites_nonempty_p71 (levelSide_pos_p71 hs0 1) hs_dvd q with ⟨x, hx⟩
  let ℓ := levelSide s (j.val + 1)
  let m := L / ℓ
  let c₀ : Torus d m := fun i => (((x i).val / ℓ : ℕ) : ZMod m)
  let box : Finset (Torus d m) :=
    Fintype.piFinset fun i : Fin d => ({c₀ i, c₀ i - 1, c₀ i + 1} : Finset (ZMod m))
  have hsub : (S.filter fun c =>
      cubeSites L (levelSide s 1) q ⊆
        blockNeighborhood (⟨j, c⟩ : GridBlock d s k L)) ⊆ box := by
    intro c hc
    have hxq : x ∈ blockNeighborhood (⟨j, c⟩ : GridBlock d s k L) :=
      (Finset.mem_filter.mp hc).2 hx
    unfold blockNeighborhood at hxq
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hxq
    rcases hxq with ⟨c', hc'_nbr, hxc'⟩
    have hc'_eq : c' = c₀ := by
      ext i
      simp only [blockSites, cubeSites, Finset.mem_filter, Finset.mem_univ, true_and] at hxc'
      dsimp [c₀]
      rw [hxc' i, ZMod.natCast_zmod_val]
    rw [hc'_eq] at hc'_nbr
    rw [Fintype.mem_piFinset]
    intro i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hc'_nbr with hEq | hgn
    · left; exact hEq.symm ▸ rfl
    · rcases hgn.2 i with h1 | h2 | h3
      · left; exact h1.symm
      · right; left; rw [h2]; ring
      · right; right; exact h3
  calc (S.filter _).card ≤ box.card := Finset.card_le_card hsub
    _ = ∏ i : Fin d, ({c₀ i, c₀ i - 1, c₀ i + 1} : Finset (ZMod m)).card :=
          Fintype.card_piFinset _
    _ ≤ ∏ _ : Fin d, 3 := by
          refine Finset.prod_le_prod' fun i _ => ?_
          calc ({c₀ i, c₀ i - 1, c₀ i + 1} : Finset (ZMod m)).card
              ≤ ({c₀ i - 1, c₀ i + 1} : Finset (ZMod m)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({c₀ i + 1} : Finset (ZMod m)).card + 1 + 1 :=
                Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ = 3 := by simp
    _ = 3 ^ d := by simp [Finset.prod_const]

private lemma sum_payCountIn_blockNeighborhood_le {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 2 ≤ k) (hs0 : 0 < s) (hdiv : levelSide s k ∣ L)
    (hk0 : 0 < k) (lam : Leaf d s k L)
    (j : Fin k) (S : Finset (Torus d (L / levelSide s (j.val + 1)))) :
    (∑ c ∈ S, payCountIn hk0 lam (blockNeighborhood (⟨j, c⟩ : GridBlock d s k L))) ≤
      3 ^ d * payCount hk0 lam := by
  letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
  let kind := leafCubeKind hk0 lam
  let inN (c : Torus d (L / levelSide s (j.val + 1)))
      (q : Torus d (L / levelSide s 1)) : Prop :=
    cubeSites L (levelSide s 1) q ⊆ blockNeighborhood (⟨j, c⟩ : GridBlock d s k L)
  let T₁ := (Finset.univ : Finset (Torus d (L / levelSide s 1))).filter fun q => kind q = .n
  let T₂ := ((Finset.univ : Finset (Torus d (L / levelSide s 1))).product Finset.univ).filter
    fun p => gridNeighbor p.1 p.2 ∧ kind p.1 = .e ∧ kind p.2 = .h
  have hrew : ∀ c ∈ S, payCountIn hk0 lam (blockNeighborhood (⟨j, c⟩ : GridBlock d s k L)) =
      (T₁.filter fun q => inN c q).card +
        (T₂.filter fun p => inN c p.1 ∧ inN c p.2).card := by
    intro c _
    unfold payCountIn
    dsimp only
    congr 1
    · congr 1; ext q
      simp only [T₁, inN, kind, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    · congr 1; ext p
      simp only [T₂, inN, kind, Finset.mem_filter]
      tauto
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib]
  rw [sum_card_filter_comm S T₁ (fun c q => inN c q)]
  rw [sum_card_filter_comm S T₂ (fun c p => inN c p.1 ∧ inN c p.2)]
  have hsum1 : (∑ q ∈ T₁, (S.filter fun c => inN c q).card) ≤ 3 ^ d * T₁.card := by
    calc (∑ q ∈ T₁, (S.filter fun c => inN c q).card)
        ≤ ∑ _ ∈ T₁, 3 ^ d := Finset.sum_le_sum fun q _ =>
            card_filter_blockNeighborhood_le hk hs0 hdiv j S q
      _ = T₁.card * 3 ^ d := by simp [Finset.sum_const]
      _ = 3 ^ d * T₁.card := Nat.mul_comm _ _
  have hsum2 : (∑ p ∈ T₂, (S.filter fun c => inN c p.1 ∧ inN c p.2).card) ≤ 3 ^ d * T₂.card := by
    calc (∑ p ∈ T₂, (S.filter fun c => inN c p.1 ∧ inN c p.2).card)
        ≤ ∑ p ∈ T₂, (S.filter fun c => inN c p.1).card := Finset.sum_le_sum fun p _ =>
            Finset.card_le_card fun c hc => by
              simp only [Finset.mem_filter] at hc ⊢
              exact ⟨hc.1, hc.2.1⟩
      _ ≤ ∑ _ ∈ T₂, 3 ^ d := Finset.sum_le_sum fun p _ =>
            card_filter_blockNeighborhood_le hk hs0 hdiv j S p.1
      _ = T₂.card * 3 ^ d := by simp [Finset.sum_const]
      _ = 3 ^ d * T₂.card := Nat.mul_comm _ _
  calc (∑ q ∈ T₁, (S.filter fun c => inN c q).card) +
        (∑ p ∈ T₂, (S.filter fun c => inN c p.1 ∧ inN c p.2).card)
      ≤ 3 ^ d * T₁.card + 3 ^ d * T₂.card := Nat.add_le_add hsum1 hsum2
    _ = 3 ^ d * (T₁.card + T₂.card) := (Nat.mul_add _ _ _).symm
    _ = 3 ^ d * payCount hk0 lam := rfl

private noncomputable def badCoords {d s k L : ℕ}
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (lam : Leaf d s k L) (j : Fin k) :
    Finset (Torus d (L / levelSide s (j.val + 1))) :=
  letI := Classical.decPred fun c : Torus d (L / levelSide s (j.val + 1)) =>
    (⟨j, c⟩ : GridBlock d s k L) ∈ lam.read ∧
      (lam.label ⟨j, c⟩ = some .n ∨
        ∃ c' : Torus d (L / levelSide s (j.val + 1)),
          gridNeighbor c c' ∧
          (⟨j, c'⟩ : GridBlock d s k L) ∈ lam.read ∧
          lam.label ⟨j, c'⟩ ≠ lam.label ⟨j, c⟩)
  Finset.univ.filter fun c =>
    (⟨j, c⟩ : GridBlock d s k L) ∈ lam.read ∧
      (lam.label ⟨j, c⟩ = some .n ∨
        ∃ c' : Torus d (L / levelSide s (j.val + 1)),
          gridNeighbor c c' ∧
          (⟨j, c'⟩ : GridBlock d s k L) ∈ lam.read ∧
          lam.label ⟨j, c'⟩ ≠ lam.label ⟨j, c⟩)

private lemma blockSites_subset_blockNeighborhood {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (j : Fin k) {c c' : Torus d (L / levelSide s (j.val + 1))}
    (h : c' = c ∨ gridNeighbor c c') :
    blockSites (⟨j, c'⟩ : GridBlock d s k L) ⊆
      blockNeighborhood (⟨j, c⟩ : GridBlock d s k L) := by
  intro x hx
  unfold blockNeighborhood
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨c', h, hx⟩

private lemma exists_cube2d_containing_pair {d m : ℕ} [NeZero m]
    {c c' : Torus d m} (hgn : gridNeighbor c c') :
    ∃ corner : Torus d m,
      let cube2d : Finset (Torus d m) :=
        (Finset.univ : Finset (Fin d → Fin 2)).image fun δ i =>
          corner i + ((δ i).val : ZMod m)
      c ∈ cube2d ∧ c' ∈ cube2d ∧
      ∀ c'' ∈ cube2d, c'' = c ∨ gridNeighbor c c'' := by
  let corner : Torus d m := fun i => if c i = c' i + 1 then c' i else c i
  refine ⟨corner, ?_, ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun i => if c i = c' i + 1 then 1 else 0, ?_⟩
    ext i; dsimp [corner]
    split_ifs with h
    · simp [h]
    · simp
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun i => if c i = c' i + 1 then 0 else if c' i = c i then 0 else 1, ?_⟩
    ext i; dsimp [corner]
    split_ifs with h1 h2
    · simp
    · simp [h2]
    · rcases hgn.2 i with heq | hsucc | hpred
      · exact absurd heq h2
      · simp [hsucc]
      · exact absurd hpred h1
  · intro c'' hc''
    by_cases hEq : c'' = c
    · exact Or.inl hEq
    · refine Or.inr ⟨fun h => hEq h.symm, fun i => ?_⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hc''
      rcases hc'' with ⟨δ, rfl⟩
      dsimp [corner]
      rcases δ i with ⟨_ | _ | n, hn⟩
      · split_ifs with h1
        · right; right; simpa using h1
        · left; simp
      · split_ifs with h1
        · left; simpa using h1.symm
        · right; left; simp
      · omega

private lemma bad_payCountIn_lower {d s k L M : ℕ} {b c_51 : ℝ}
    (hb0 : 0 < b) (hb1 : b ≤ 1 / 16) (hc51 : 0 < c_51)
    [NeZero L] [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk0 : 0 < k) (W : Finset (Torus d L))
    (h51_n : ∀ B ∈ (leafOf (s := s) hk0 M b W).read, (leafOf (s := s) hk0 M b W).label B = some .n →
      c_51 * levelGap b (B.1.val + 1) *
          (((levelSide s (B.1.val + 1) / s : ℕ) : ℝ) ^ (d - 1)) ≤
        (payCountIn hk0 (leafOf (s := s) hk0 M b W) (blockSites B) : ℝ))
    (h51_eh : ∀ (j : Fin k) (c₁ c₂ : Torus d (L / levelSide s (j.val + 1))),
      gridNeighbor c₁ c₂ →
      (⟨j, c₁⟩ : GridBlock d s k L) ∈ (leafOf (s := s) hk0 M b W).read →
      (⟨j, c₂⟩ : GridBlock d s k L) ∈ (leafOf (s := s) hk0 M b W).read →
      (leafOf (s := s) hk0 M b W).label ⟨j, c₁⟩ = some .e →
      (leafOf (s := s) hk0 M b W).label ⟨j, c₂⟩ = some .h →
      ∀ (corner : Torus d (L / levelSide s (j.val + 1))),
        let cube2d : Finset (Torus d (L / levelSide s (j.val + 1))) :=
          (Finset.univ : Finset (Fin d → Fin 2)).image fun δ i =>
            corner i + ((δ i).val : ZMod (L / levelSide s (j.val + 1)))
        c₁ ∈ cube2d → c₂ ∈ cube2d →
        let B0 : Finset (Torus d L) := cube2d.biUnion fun c' => blockSites ⟨j, c'⟩
        c_51 * (((levelSide s (j.val + 1) / s : ℕ) : ℝ) ^ (d - 1)) ≤
          (payCountIn hk0 (leafOf (s := s) hk0 M b W) B0 : ℝ))
    (j : Fin k) {c : Torus d (L / levelSide s (j.val + 1))}
    (hc : c ∈ badCoords (leafOf (s := s) hk0 M b W) j) :
    c_51 * levelGap b (j.val + 1) *
        (((levelSide s (j.val + 1) / s : ℕ) : ℝ) ^ (d - 1)) ≤
      (payCountIn hk0 (leafOf (s := s) hk0 M b W)
        (blockNeighborhood (⟨j, c⟩ : GridBlock d s k L)) : ℝ) := by
  let lam := leafOf (s := s) hk0 M b W
  unfold badCoords at hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
  rcases hc with ⟨hc_read, h_n | ⟨c', hgn, hc'_read, hneq⟩⟩
  · have h1 := h51_n ⟨j, c⟩ hc_read h_n
    have h2 : (payCountIn hk0 lam (blockSites ⟨j, c⟩) : ℝ) ≤
        (payCountIn hk0 lam (blockNeighborhood ⟨j, c⟩) : ℝ) :=
      Nat.cast_le.mpr (payCountIn_mono_p71 hk0 lam
        (blockSites_subset_blockNeighborhood j (Or.inl rfl)))
    exact h1.trans h2
  · have hlbl_c : lam.label ⟨j, c⟩ = some (blockLabelOf b W ⟨j, c⟩) := by
      change (⟨j, c⟩ : GridBlock d s k L) ∈ runReading hk0 M (blockLabelOf b W) at hc_read
      simp [lam, leafOf, hc_read]
    have hlbl_c' : lam.label ⟨j, c'⟩ = some (blockLabelOf b W ⟨j, c'⟩) := by
      change (⟨j, c'⟩ : GridBlock d s k L) ∈ runReading hk0 M (blockLabelOf b W) at hc'_read
      simp [lam, leafOf, hc'_read]
    rcases hc_case : blockLabelOf b W ⟨j, c⟩ with _ | _ | _ <;>
      rcases hc'_case : blockLabelOf b W ⟨j, c'⟩ with _ | _ | _
    · rw [hc_case] at hlbl_c; rw [hc'_case] at hlbl_c'
      exact absurd (hlbl_c'.trans hlbl_c.symm) hneq
    · rw [hc_case] at hlbl_c; rw [hc'_case] at hlbl_c'
      rcases exists_cube2d_containing_pair hgn with ⟨corner, hmem1, hmem2, hsub⟩
      have heh := h51_eh j c c' hgn hc_read hc'_read hlbl_c hlbl_c' corner hmem1 hmem2
      have hB0_sub :
          ((Finset.univ : Finset (Fin d → Fin 2)).image (fun δ i =>
            corner i + ((δ i).val : ZMod (L / levelSide s (j.val + 1))))).biUnion
            (fun c'' => blockSites (⟨j, c''⟩ : GridBlock d s k L)) ⊆
          blockNeighborhood (⟨j, c⟩ : GridBlock d s k L) := by
        refine Finset.biUnion_subset.mpr fun c'' hc'' => ?_
        exact blockSites_subset_blockNeighborhood j (hsub c'' hc'')
      have hgap1 : levelGap b (j.val + 1) ≤ 1 := levelGap_le_one hb0 hb1 j.val
      have hfac_nn : (0 : ℝ) ≤ (((levelSide s (j.val + 1) / s : ℕ) : ℝ) ^ (d - 1)) := by
        positivity
      calc c_51 * levelGap b (j.val + 1) * (((levelSide s (j.val + 1) / s : ℕ) : ℝ) ^ (d - 1))
          ≤ c_51 * 1 * (((levelSide s (j.val + 1) / s : ℕ) : ℝ) ^ (d - 1)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgap1 hc51.le) hfac_nn
        _ = c_51 * (((levelSide s (j.val + 1) / s : ℕ) : ℝ) ^ (d - 1)) := by ring
        _ ≤ _ := heh.trans (Nat.cast_le.mpr (payCountIn_mono_p71 hk0 lam hB0_sub))
    · rw [hc'_case] at hlbl_c'
      have h1 := h51_n ⟨j, c'⟩ hc'_read hlbl_c'
      have h2 : (payCountIn hk0 lam (blockSites ⟨j, c'⟩) : ℝ) ≤
          (payCountIn hk0 lam (blockNeighborhood ⟨j, c⟩) : ℝ) :=
        Nat.cast_le.mpr (payCountIn_mono_p71 hk0 lam
          (blockSites_subset_blockNeighborhood j (Or.inr hgn)))
      exact h1.trans h2
    · rw [hc_case] at hlbl_c; rw [hc'_case] at hlbl_c'
      rcases exists_cube2d_containing_pair hgn with ⟨corner, hmem1, hmem2, hsub⟩
      have heh := h51_eh j c' c (gridNeighbor_symm_p71 hgn) hc'_read hc_read
        hlbl_c' hlbl_c corner hmem2 hmem1
      have hB0_sub :
          ((Finset.univ : Finset (Fin d → Fin 2)).image (fun δ i =>
            corner i + ((δ i).val : ZMod (L / levelSide s (j.val + 1))))).biUnion
            (fun c'' => blockSites (⟨j, c''⟩ : GridBlock d s k L)) ⊆
          blockNeighborhood (⟨j, c⟩ : GridBlock d s k L) := by
        refine Finset.biUnion_subset.mpr fun c'' hc'' => ?_
        exact blockSites_subset_blockNeighborhood j (hsub c'' hc'')
      have hgap1 : levelGap b (j.val + 1) ≤ 1 := levelGap_le_one hb0 hb1 j.val
      have hfac_nn : (0 : ℝ) ≤ (((levelSide s (j.val + 1) / s : ℕ) : ℝ) ^ (d - 1)) := by
        positivity
      calc c_51 * levelGap b (j.val + 1) * (((levelSide s (j.val + 1) / s : ℕ) : ℝ) ^ (d - 1))
          ≤ c_51 * 1 * (((levelSide s (j.val + 1) / s : ℕ) : ℝ) ^ (d - 1)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgap1 hc51.le) hfac_nn
        _ = c_51 * (((levelSide s (j.val + 1) / s : ℕ) : ℝ) ^ (d - 1)) := by ring
        _ ≤ _ := heh.trans (Nat.cast_le.mpr (payCountIn_mono_p71 hk0 lam hB0_sub))
    · rw [hc_case] at hlbl_c; rw [hc'_case] at hlbl_c'
      exact absurd (hlbl_c'.trans hlbl_c.symm) hneq
    · rw [hc'_case] at hlbl_c'
      have h1 := h51_n ⟨j, c'⟩ hc'_read hlbl_c'
      have h2 : (payCountIn hk0 lam (blockSites ⟨j, c'⟩) : ℝ) ≤
          (payCountIn hk0 lam (blockNeighborhood ⟨j, c⟩) : ℝ) :=
        Nat.cast_le.mpr (payCountIn_mono_p71 hk0 lam
          (blockSites_subset_blockNeighborhood j (Or.inr hgn)))
      exact h1.trans h2
    · rw [hc_case] at hlbl_c
      have h1 := h51_n ⟨j, c⟩ hc_read hlbl_c
      have h2 : (payCountIn hk0 lam (blockSites ⟨j, c⟩) : ℝ) ≤
          (payCountIn hk0 lam (blockNeighborhood ⟨j, c⟩) : ℝ) :=
        Nat.cast_le.mpr (payCountIn_mono_p71 hk0 lam
          (blockSites_subset_blockNeighborhood j (Or.inl rfl)))
      exact h1.trans h2
    · rw [hc_case] at hlbl_c
      have h1 := h51_n ⟨j, c⟩ hc_read hlbl_c
      have h2 : (payCountIn hk0 lam (blockSites ⟨j, c⟩) : ℝ) ≤
          (payCountIn hk0 lam (blockNeighborhood ⟨j, c⟩) : ℝ) :=
        Nat.cast_le.mpr (payCountIn_mono_p71 hk0 lam
          (blockSites_subset_blockNeighborhood j (Or.inl rfl)))
      exact h1.trans h2
    · rw [hc_case] at hlbl_c
      have h1 := h51_n ⟨j, c⟩ hc_read hlbl_c
      have h2 : (payCountIn hk0 lam (blockSites ⟨j, c⟩) : ℝ) ≤
          (payCountIn hk0 lam (blockNeighborhood ⟨j, c⟩) : ℝ) :=
        Nat.cast_le.mpr (payCountIn_mono_p71 hk0 lam
          (blockSites_subset_blockNeighborhood j (Or.inl rfl)))
      exact h1.trans h2

private lemma card_badCoords_le {d s k L M : ℕ} {b c_51 : ℝ}
    (hk : 2 ≤ k) (hb0 : 0 < b) (hb1 : b ≤ 1 / 16) (hM : 20 ≤ M) (hs : M + 2 ≤ s)
    (hc51 : 0 < c_51)
    [NeZero L] [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hdiv : levelSide s k ∣ L) (hk0 : 0 < k) (W : Finset (Torus d L))
    (h51_n : ∀ B ∈ (leafOf (s := s) hk0 M b W).read, (leafOf (s := s) hk0 M b W).label B = some .n →
      c_51 * levelGap b (B.1.val + 1) *
          (((levelSide s (B.1.val + 1) / s : ℕ) : ℝ) ^ (d - 1)) ≤
        (payCountIn hk0 (leafOf (s := s) hk0 M b W) (blockSites B) : ℝ))
    (h51_eh : ∀ (j : Fin k) (c₁ c₂ : Torus d (L / levelSide s (j.val + 1))),
      gridNeighbor c₁ c₂ →
      (⟨j, c₁⟩ : GridBlock d s k L) ∈ (leafOf (s := s) hk0 M b W).read →
      (⟨j, c₂⟩ : GridBlock d s k L) ∈ (leafOf (s := s) hk0 M b W).read →
      (leafOf (s := s) hk0 M b W).label ⟨j, c₁⟩ = some .e →
      (leafOf (s := s) hk0 M b W).label ⟨j, c₂⟩ = some .h →
      ∀ (corner : Torus d (L / levelSide s (j.val + 1))),
        let cube2d : Finset (Torus d (L / levelSide s (j.val + 1))) :=
          (Finset.univ : Finset (Fin d → Fin 2)).image fun δ i =>
            corner i + ((δ i).val : ZMod (L / levelSide s (j.val + 1)))
        c₁ ∈ cube2d → c₂ ∈ cube2d →
        let B0 : Finset (Torus d L) := cube2d.biUnion fun c' => blockSites ⟨j, c'⟩
        c_51 * (((levelSide s (j.val + 1) / s : ℕ) : ℝ) ^ (d - 1)) ≤
          (payCountIn hk0 (leafOf (s := s) hk0 M b W) B0 : ℝ))
    (j : Fin k) :
    ((badCoords (leafOf (s := s) hk0 M b W) j).card : ℝ) ≤
      cBad d b s c_51 j.val * (payCount hk0 (leafOf (s := s) hk0 M b W) : ℝ) := by
  have hs0 : 0 < s := by omega
  let lam := leafOf (s := s) hk0 M b W
  let w : ℝ := c_51 * levelGap b (j.val + 1) *
    (((levelSide s (j.val + 1) / s : ℕ) : ℝ) ^ (d - 1))
  have hw : 0 < w := by
    dsimp [w]
    have hgap : 0 < levelGap b (j.val + 1) := levelGap_pos hb0 j.val
    have hdiv_pos : 0 < levelSide s (j.val + 1) / s := by
      rw [levelSide_div_s hs0]; exact pow_pos hs0 _
    have hdiv_real : (0 : ℝ) < ((levelSide s (j.val + 1) / s : ℕ) : ℝ) :=
      Nat.cast_pos.mpr hdiv_pos
    positivity
  have hsum : ((badCoords lam j).card : ℝ) * w ≤
      ((3 : ℝ) ^ d) * (payCount hk0 lam : ℝ) := by
    calc ((badCoords lam j).card : ℝ) * w
        = ∑ _ ∈ badCoords lam j, w := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ badCoords lam j,
            (payCountIn hk0 lam (blockNeighborhood (⟨j, c⟩ : GridBlock d s k L)) : ℝ) :=
          Finset.sum_le_sum fun c hc =>
            bad_payCountIn_lower hb0 hb1 hc51 hk0 W h51_n h51_eh j hc
      _ = ((∑ c ∈ badCoords lam j,
            payCountIn hk0 lam (blockNeighborhood (⟨j, c⟩ : GridBlock d s k L)) : ℕ) : ℝ) := by
          push_cast; rfl
      _ ≤ ((3 ^ d * payCount hk0 lam : ℕ) : ℝ) :=
          Nat.cast_le.mpr
            (sum_payCountIn_blockNeighborhood_le hk hs0 hdiv hk0 lam j (badCoords lam j))
      _ = ((3 : ℝ) ^ d) * (payCount hk0 lam : ℝ) := by push_cast; rfl
  rw [cBad]
  calc ((badCoords lam j).card : ℝ)
      = (((badCoords lam j).card : ℝ) * w) / w := by field_simp [hw.ne']
    _ ≤ (((3 : ℝ) ^ d) * (payCount hk0 lam : ℝ)) / w :=
        div_le_div_of_nonneg_right hsum hw.le
    _ = (((3 : ℝ) ^ d) / w) * (payCount hk0 lam : ℝ) := by ring

private def splitCoords {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (lam : Leaf d s k L) (j1 : Fin k) :
    Finset (Torus d (L / levelSide s (j1.val + 1))) :=
  Finset.univ.filter fun c' =>
    ∀ C ∈ blockChildren (⟨j1, c'⟩ : GridBlock d s k L), C ∈ lam.read

private lemma card_splitCoords_le {d s k L : ℕ}
    (hk : 2 ≤ k) (hs0 : 0 < s)
    [NeZero L] [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hdiv : levelSide s k ∣ L) (hk0 : 0 < k) (lam : Leaf d s k L)
    (h51_split : ∀ B' : GridBlock d s k L,
      0 < B'.1.val → (∀ C ∈ blockChildren B', C ∈ lam.read) →
      1 ≤ payCountIn hk0 lam (blockNeighborhood B'))
    (j1 : Fin k) (hj1 : 0 < j1.val) :
    (splitCoords lam j1).card ≤ 3 ^ d * payCount hk0 lam := by
  calc (splitCoords lam j1).card
      = ∑ _ ∈ splitCoords lam j1, 1 := by simp
    _ ≤ ∑ c' ∈ splitCoords lam j1,
          payCountIn hk0 lam (blockNeighborhood (⟨j1, c'⟩ : GridBlock d s k L)) :=
        Finset.sum_le_sum fun c' hc' =>
          h51_split ⟨j1, c'⟩ hj1 (Finset.mem_filter.mp hc').2
    _ ≤ 3 ^ d * payCount hk0 lam :=
        sum_payCountIn_blockNeighborhood_le hk hs0 hdiv hk0 lam j1 (splitCoords lam j1)

/-! #### Graph reachability and path propagation -/

private def Reach {α : Type*} (step : α → α → Prop) (x y : α) : Prop :=
  ∃ (r : ℕ) (p : ℕ → α), p 0 = x ∧ p r = y ∧ ∀ a < r, step (p a) (p (a + 1))

private lemma Reach.refl {α : Type*} {step : α → α → Prop} (x : α) : Reach step x x :=
  ⟨0, fun _ => x, rfl, rfl, fun _ ha => absurd ha (Nat.not_lt_zero _)⟩

private lemma Reach.single {α : Type*} {step : α → α → Prop} {x y : α} (h : step x y) :
    Reach step x y :=
  ⟨1, fun a => if a = 0 then x else y, rfl, rfl, fun a ha => by
    obtain rfl : a = 0 := by omega
    simpa using h⟩

private lemma Reach.trans {α : Type*} {step : α → α → Prop} {x y z : α}
    (h1 : Reach step x y) (h2 : Reach step y z) : Reach step x z := by
  rcases h1 with ⟨r₁, p₁, hp10, hp1r, hstep1⟩
  rcases h2 with ⟨r₂, p₂, hp20, hp2r, hstep2⟩
  refine ⟨r₁ + r₂, fun a => if a ≤ r₁ then p₁ a else p₂ (a - r₁), ?_, ?_, ?_⟩
  · simp [hp10]
  · by_cases hr2 : r₂ = 0
    · subst hr2; simp [hp1r, ← hp2r, hp20]
    · have hnot : ¬ (r₁ + r₂ ≤ r₁) := by omega
      simp [hnot, hp2r]
  · intro a ha
    by_cases ha1 : a < r₁
    · have hle1 : a ≤ r₁ := Nat.le_of_lt ha1
      have hle2 : a + 1 ≤ r₁ := ha1
      simp only [hle1, hle2, ↓reduceIte]
      exact hstep1 a ha1
    · by_cases ha2 : a = r₁
      · subst ha2
        have hnot : ¬ (a + 1 ≤ a) := by omega
        have hsub : a + 1 - a = 1 := by omega
        simp only [le_rfl, hnot, ↓reduceIte, hsub, hp1r, ← hp20]
        exact hstep2 0 (by omega)
      · have hnot1 : ¬ (a ≤ r₁) := by omega
        have hnot2 : ¬ (a + 1 ≤ r₁) := by omega
        have hsub : a + 1 - r₁ = (a - r₁) + 1 := by omega
        simp only [hnot1, hnot2, ↓reduceIte, hsub]
        exact hstep2 (a - r₁) (by omega)

private lemma Reach.symm {α : Type*} {step : α → α → Prop}
    (hsym : ∀ u v, step u v → step v u) {x y : α} (h : Reach step x y) :
    Reach step y x := by
  rcases h with ⟨r, p, hp0, hpr, hstep⟩
  refine ⟨r, fun a => p (r - a), by simp [hpr], by simp [hp0], fun a ha => ?_⟩
  dsimp only
  have hsub : r - a = (r - (a + 1)) + 1 := by omega
  rw [hsub]
  exact hsym _ _ (hstep (r - (a + 1)) (by omega))

private lemma eq_along_path {α β : Type*} {step : α → α → Prop}
    (S : α → Prop) (f₁ f₂ : α → β)
    (hS : ∀ z, S z → f₁ z = f₂ z)
    (hstep₁ : ∀ z w, ¬ S z → step z w → f₁ z = f₁ w)
    (hstep₂ : ∀ z w, ¬ S z → step z w → f₂ z = f₂ w) :
    ∀ {r : ℕ} (p : ℕ → α), S (p r) → (∀ a < r, step (p a) (p (a + 1))) → f₁ (p 0) = f₂ (p 0)
  | 0, p, hpr, _ => hS (p 0) hpr
  | r + 1, p, hpr, hstep => by
      by_cases h0 : S (p 0)
      · exact hS (p 0) h0
      · have ih := eq_along_path S f₁ f₂ hS hstep₁ hstep₂ (fun a => p (a + 1)) hpr
          (fun a ha => hstep (a + 1) (by omega))
        have hs0 : step (p 0) (p 1) := hstep 0 (Nat.zero_lt_succ r)
        rw [hstep₁ (p 0) (p 1) h0 hs0, ih, ← hstep₂ (p 0) (p 1) h0 hs0]

private def torusStep {d m : ℕ} (u v : Torus d m) : Prop :=
  u = v ∨ gridNeighbor u v

private lemma torusStep_symm {d m : ℕ} (u v : Torus d m) (h : torusStep u v) : torusStep v u := by
  rcases h with rfl | hgn
  · exact Or.inl rfl
  · exact Or.inr (gridNeighbor_symm_p71 hgn)

private lemma torusStep_update_succ {d m : ℕ} (u : Torus d m) (i : Fin d) :
    torusStep u (Function.update u i (u i + 1)) := by
  by_cases h : u = Function.update u i (u i + 1)
  · exact Or.inl h
  · refine Or.inr ⟨h, fun j => ?_⟩
    by_cases hji : j = i
    · subst hji; right; left; exact Function.update_self j (u j + 1) u
    · left; exact Function.update_of_ne hji (u i + 1) u

private lemma reach_torus_update_add {d m : ℕ} (u : Torus d m) (i : Fin d) :
    ∀ n : ℕ, Reach torusStep u (Function.update u i (u i + (n : ZMod m)))
  | 0 => by
      have heq : Function.update u i (u i + ((0 : ℕ) : ZMod m)) = u := by
        ext j; by_cases hji : j = i <;> simp [hji]
      rw [heq]
      exact Reach.refl u
  | n + 1 => by
      let u_n := Function.update u i (u i + (n : ZMod m))
      have h1 : Reach torusStep u u_n := reach_torus_update_add u i n
      have h2 : Reach torusStep u_n (Function.update u_n i (u_n i + 1)) :=
        Reach.single (torusStep_update_succ u_n i)
      have heq : Function.update u_n i (u_n i + 1) =
          Function.update u i (u i + ((n + 1 : ℕ) : ZMod m)) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [u_n, add_assoc]
        · simp [u_n, hji]
      rw [← heq]
      exact h1.trans h2

private lemma exists_torus_path {d m : ℕ} [NeZero m] (x y : Torus d m) :
    Reach torusStep x y := by
  let pref (v : Torus d m) (t : ℕ) : Torus d m := fun j => if j.val < t then v j else 0
  have hpref : ∀ (v : Torus d m) (t : ℕ), t ≤ d → Reach torusStep 0 (pref v t) := by
    intro v t
    induction t with
    | zero =>
        intro _
        have h0 : pref v 0 = 0 := by ext j; simp [pref]
        rw [h0]; exact Reach.refl 0
    | succ t ih =>
        intro htd
        let i : Fin d := ⟨t, htd⟩
        have h1 : Reach torusStep 0 (pref v t) := ih (Nat.le_of_lt htd)
        have hstep := reach_torus_update_add (pref v t) i (v i).val
        have heq : Function.update (pref v t) i ((pref v t) i + ((v i).val : ZMod m)) =
            pref v (t + 1) := by
          ext j
          by_cases hji : j = i
          · subst hji
            simp [pref, i, ZMod.natCast_zmod_val]
          · have hjne : j.val ≠ t := fun h => hji (Fin.ext h)
            rw [Function.update_of_ne hji]
            dsimp [pref]
            by_cases hlt : j.val < t
            · have hlt2 : j.val < t + 1 := by omega
              simp [hlt, hlt2]
            · have hlt2 : ¬ (j.val < t + 1) := by omega
              simp [hlt, hlt2]
        rw [heq] at hstep
        exact h1.trans hstep
  have hfull : ∀ v : Torus d m, pref v d = v := fun v => by
    ext j; simp [pref, j.isLt]
  have hx : Reach torusStep 0 x := hfull x ▸ hpref x d le_rfl
  have hy : Reach torusStep 0 y := hfull y ▸ hpref y d le_rfl
  exact (hx.symm torusStep_symm).trans hy

private def finboxStep {d ℓ : ℕ} (u v : Fin d → Fin ℓ) : Prop :=
  ∀ j : Fin d, (v j).val = (u j).val ∨ (v j).val = (u j).val + 1 ∨ (u j).val = (v j).val + 1

private lemma finboxStep_symm {d ℓ : ℕ} (u v : Fin d → Fin ℓ) (h : finboxStep u v) :
    finboxStep v u := by
  intro j
  rcases h j with h1 | h2 | h3
  · exact Or.inl h1.symm
  · exact Or.inr (Or.inr h2)
  · exact Or.inr (Or.inl h3)

private lemma reach_finbox_update {d ℓ : ℕ} (hℓ : 0 < ℓ) (u : Fin d → Fin ℓ) (i : Fin d) :
    ∀ (n : ℕ) (hn : n < ℓ),
      Reach finboxStep (Function.update u i ⟨0, hℓ⟩) (Function.update u i ⟨n, hn⟩)
  | 0, _ => Reach.refl _
  | n + 1, hn1 => by
      have hn : n < ℓ := Nat.lt_of_succ_lt hn1
      have h1 := reach_finbox_update hℓ u i n hn
      have hstep : finboxStep (Function.update u i ⟨n, hn⟩) (Function.update u i ⟨n + 1, hn1⟩) := by
        intro j
        by_cases hji : j = i
        · subst hji; right; left; simp
        · left; simp [hji]
      exact h1.trans (Reach.single hstep)

private lemma exists_finbox_path {d ℓ : ℕ} (hℓ : 0 < ℓ) (δ₁ δ₂ : Fin d → Fin ℓ) :
    Reach finboxStep δ₁ δ₂ := by
  let zeroFin : Fin d → Fin ℓ := fun _ => ⟨0, hℓ⟩
  let pref (v : Fin d → Fin ℓ) (t : ℕ) : Fin d → Fin ℓ :=
    fun j => if j.val < t then v j else ⟨0, hℓ⟩
  have hpref : ∀ (v : Fin d → Fin ℓ) (t : ℕ), t ≤ d → Reach finboxStep zeroFin (pref v t) := by
    intro v t
    induction t with
    | zero =>
        intro _
        have h0 : pref v 0 = zeroFin := by ext j; simp [pref, zeroFin]
        rw [h0]; exact Reach.refl _
    | succ t ih =>
        intro htd
        let i : Fin d := ⟨t, htd⟩
        have h1 : Reach finboxStep zeroFin (pref v t) := ih (Nat.le_of_lt htd)
        have hstep := reach_finbox_update hℓ (pref v t) i (v i).val (v i).isLt
        have heq0 : Function.update (pref v t) i ⟨0, hℓ⟩ = pref v t := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [pref, i]
          · simp [hji]
        have heq1 : Function.update (pref v t) i ⟨(v i).val, (v i).isLt⟩ = pref v (t + 1) := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [pref, i]
          · have hjne : j.val ≠ t := fun h => hji (Fin.ext h)
            rw [Function.update_of_ne hji]
            dsimp [pref]
            by_cases hlt : j.val < t
            · have hlt2 : j.val < t + 1 := by omega
              simp [hlt, hlt2]
            · have hlt2 : ¬ (j.val < t + 1) := by omega
              simp [hlt, hlt2]
        rw [heq0, heq1] at hstep
        exact h1.trans hstep
  have hfull : ∀ v : Fin d → Fin ℓ, pref v d = v := fun v => by
    ext j; simp [pref, j.isLt]
  have h1 : Reach finboxStep zeroFin δ₁ := hfull δ₁ ▸ hpref δ₁ d le_rfl
  have h2 : Reach finboxStep zeroFin δ₂ := hfull δ₂ ▸ hpref δ₂ d le_rfl
  exact (h1.symm finboxStep_symm).trans h2

/-! #### Children parameterization and density inheritance -/

private def prevLevel {k : ℕ} (j1 : Fin k) : Fin k :=
  ⟨j1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j1.isLt⟩

private def succLevel {k : ℕ} (j : Fin (k - 1)) : Fin k :=
  ⟨j.val + 1, by omega⟩

private def childCoord {d s k L : ℕ} (j1 : Fin k)
    (c' : Torus d (L / levelSide s (j1.val + 1)))
    (δ : Fin d → Fin (levelSide s ((prevLevel j1).val + 1))) :
    Torus d (L / levelSide s ((prevLevel j1).val + 1)) :=
  let ℓ := levelSide s ((prevLevel j1).val + 1)
  fun i => (((c' i).val * ℓ + (δ i).val : ℕ) : ZMod (L / ℓ))

private lemma levelSide_sq_of_pos {s k : ℕ} (j1 : Fin k) (hj1 : 0 < j1.val) :
    levelSide s (j1.val + 1) =
      levelSide s ((prevLevel j1).val + 1) * levelSide s ((prevLevel j1).val + 1) := by
  have hj : j1.val + 1 = (prevLevel j1).val + 2 := by
    dsimp [prevLevel]; omega
  rw [hj]
  change (levelSide s ((prevLevel j1).val + 1)) ^ 2 = _
  ring

private lemma childCoord_val {d s k L : ℕ}
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 2 ≤ k) (hs0 : 0 < s) (hdiv : levelSide s k ∣ L)
    (j1 : Fin k) (hj1 : 0 < j1.val)
    (c' : Torus d (L / levelSide s (j1.val + 1)))
    (δ : Fin d → Fin (levelSide s ((prevLevel j1).val + 1))) (i : Fin d) :
    (childCoord j1 c' δ i).val =
      (c' i).val * levelSide s ((prevLevel j1).val + 1) + (δ i).val := by
  let ℓ := levelSide s ((prevLevel j1).val + 1)
  have hℓ : 0 < ℓ := levelSide_pos_p71 hs0 _
  have hdvd1 : levelSide s (j1.val + 1) ∣ L := levelSide_dvd_L hk hdiv j1
  have hsq : levelSide s (j1.val + 1) = ℓ * ℓ := levelSide_sq_of_pos j1 hj1
  have hL : L = (L / levelSide s (j1.val + 1)) * (ℓ * ℓ) := by
    rw [← hsq, Nat.div_mul_cancel hdvd1]
  have hm0 : L / ℓ = (L / levelSide s (j1.val + 1)) * ℓ := by
    calc L / ℓ = ((L / levelSide s (j1.val + 1)) * ℓ * ℓ) / ℓ := by
            congr 1; linarith [hL]
      _ = (L / levelSide s (j1.val + 1)) * ℓ := Nat.mul_div_cancel _ hℓ
  letI : NeZero (L / levelSide s (j1.val + 1)) := hgrid j1
  have hc' : (c' i).val < L / levelSide s (j1.val + 1) := ZMod.val_lt (c' i)
  have hδ : (δ i).val < ℓ := (δ i).isLt
  have hlt : (c' i).val * ℓ + (δ i).val < L / ℓ := by
    rw [hm0]
    have hle : (c' i).val + 1 ≤ L / levelSide s (j1.val + 1) := hc'
    calc (c' i).val * ℓ + (δ i).val
        < (c' i).val * ℓ + ℓ := Nat.add_lt_add_left hδ _
      _ = ((c' i).val + 1) * ℓ := by ring
      _ ≤ (L / levelSide s (j1.val + 1)) * ℓ := Nat.mul_le_mul_right ℓ hle
  exact ZMod.val_natCast_of_lt hlt

private lemma mem_blockChildren_iff {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 2 ≤ k) (hs0 : 0 < s) (hdiv : levelSide s k ∣ L)
    (j1 : Fin k) (hj1 : 0 < j1.val)
    (c' : Torus d (L / levelSide s (j1.val + 1)))
    (C : GridBlock d s k L) :
    C ∈ blockChildren (⟨j1, c'⟩ : GridBlock d s k L) ↔
      ∃ δ : Fin d → Fin (levelSide s ((prevLevel j1).val + 1)),
        C = ⟨prevLevel j1, childCoord j1 c' δ⟩ := by
  let ℓ := levelSide s ((prevLevel j1).val + 1)
  have hℓ : 0 < ℓ := levelSide_pos_p71 hs0 _
  have hratio : levelSide s (j1.val + 1) / ℓ = ℓ := by
    rw [levelSide_sq_of_pos j1 hj1, Nat.mul_div_cancel _ hℓ]
  constructor
  · intro hC
    rcases C with ⟨jC, c⟩
    unfold blockChildren at hC
    simp only [hj1, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hC
    rcases hC with ⟨hEq, hdiv_c⟩
    change jC = prevLevel j1 at hEq
    subst hEq
    change ∀ i, (c i).val / (levelSide s (j1.val + 1) / ℓ) = (c' i).val at hdiv_c
    rw [hratio] at hdiv_c
    refine ⟨fun i => ⟨(c i).val % ℓ, Nat.mod_lt _ hℓ⟩, ?_⟩
    congr 1
    ext i
    letI : NeZero (L / ℓ) := hgrid (prevLevel j1)
    apply ZMod.val_injective
    rw [childCoord_val hk hs0 hdiv j1 hj1 c' _ i]
    dsimp only
    rw [← hdiv_c i, Nat.div_add_mod']
  · rintro ⟨δ, rfl⟩
    unfold blockChildren
    simp only [hj1, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨rfl, fun i => ?_⟩
    change (childCoord j1 c' δ i).val / (levelSide s (j1.val + 1) / ℓ) = (c' i).val
    rw [hratio, childCoord_val hk hs0 hdiv j1 hj1 c' δ i]
    exact mul_add_div_of_lt_p71 (δ i).isLt

private lemma blockChildren_nonempty_p71 {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 2 ≤ k) (hs0 : 0 < s) (hdiv : levelSide s k ∣ L)
    (B' : GridBlock d s k L) (hB' : 0 < B'.1.val) :
    (blockChildren B').Nonempty := by
  rcases B' with ⟨j1, c'⟩
  have hℓ : 0 < levelSide s ((prevLevel j1).val + 1) := levelSide_pos_p71 hs0 _
  let δ₀ : Fin d → Fin (levelSide s ((prevLevel j1).val + 1)) := fun _ => ⟨0, hℓ⟩
  refine ⟨⟨prevLevel j1, childCoord j1 c' δ₀⟩, ?_⟩
  rw [mem_blockChildren_iff hk hs0 hdiv j1 hB' c']
  exact ⟨δ₀, rfl⟩

private lemma childCoord_inj {d s k L : ℕ}
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 2 ≤ k) (hs0 : 0 < s) (hdiv : levelSide s k ∣ L)
    (j1 : Fin k) (hj1 : 0 < j1.val)
    {c'₁ c'₂ : Torus d (L / levelSide s (j1.val + 1))}
    {δ₁ δ₂ : Fin d → Fin (levelSide s ((prevLevel j1).val + 1))}
    (h : childCoord j1 c'₁ δ₁ = childCoord j1 c'₂ δ₂) :
    c'₁ = c'₂ ∧ δ₁ = δ₂ := by
  letI : NeZero (L / levelSide s (j1.val + 1)) := hgrid j1
  have hval : ∀ i : Fin d,
      (c'₁ i).val * levelSide s ((prevLevel j1).val + 1) + (δ₁ i).val =
        (c'₂ i).val * levelSide s ((prevLevel j1).val + 1) + (δ₂ i).val := by
    intro i
    have hi := congr_arg ZMod.val (congr_fun h i)
    rwa [childCoord_val hk hs0 hdiv j1 hj1, childCoord_val hk hs0 hdiv j1 hj1] at hi
  refine ⟨?_, ?_⟩
  · ext i
    apply ZMod.val_injective
    have hd := congr_arg (· / levelSide s ((prevLevel j1).val + 1)) (hval i)
    rwa [mul_add_div_of_lt_p71 (δ₁ i).isLt, mul_add_div_of_lt_p71 (δ₂ i).isLt] at hd
  · ext i
    have hm := congr_arg (· % levelSide s ((prevLevel j1).val + 1)) (hval i)
    rwa [mul_add_mod_of_lt_p71 (δ₁ i).isLt, mul_add_mod_of_lt_p71 (δ₂ i).isLt] at hm

private lemma torusStep_childCoord {d s k L : ℕ}
    (j1 : Fin k) (c' : Torus d (L / levelSide s (j1.val + 1)))
    {δ₁ δ₂ : Fin d → Fin (levelSide s ((prevLevel j1).val + 1))}
    (h : finboxStep δ₁ δ₂) :
    torusStep (childCoord j1 c' δ₁) (childCoord j1 c' δ₂) := by
  by_cases hEq : childCoord j1 c' δ₁ = childCoord j1 c' δ₂
  · exact Or.inl hEq
  · refine Or.inr ⟨hEq, fun i => ?_⟩
    rcases h i with h1 | h2 | h3
    · left
      unfold childCoord
      rw [h1]
    · right; left
      unfold childCoord
      rw [h2]; push_cast; ring
    · right; right
      unfold childCoord
      rw [h3]; push_cast; ring

private lemma subset_blockSites_card_eq_sum_children {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 2 ≤ k) (hs0 : 0 < s) (hdiv : levelSide s k ∣ L)
    (j1 : Fin k) (hj1 : 0 < j1.val)
    (c' : Torus d (L / levelSide s (j1.val + 1)))
    (S : Finset (Torus d L)) :
    (S ∩ blockSites (⟨j1, c'⟩ : GridBlock d s k L)).card =
      ∑ δ : Fin d → Fin (levelSide s ((prevLevel j1).val + 1)),
        (S ∩ blockSites (⟨prevLevel j1, childCoord j1 c' δ⟩ : GridBlock d s k L)).card := by
  let ℓ := levelSide s ((prevLevel j1).val + 1)
  have hℓ : 0 < ℓ := levelSide_pos_p71 hs0 _
  have hsq : levelSide s (j1.val + 1) = ℓ * ℓ := levelSide_sq_of_pos j1 hj1
  let whichChild (x : Torus d L) : Fin d → Fin ℓ :=
    fun i => ⟨((x i).val / ℓ) % ℓ, Nat.mod_lt _ hℓ⟩
  rw [Finset.card_eq_sum_card_fiberwise
    (f := whichChild) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun δ _ => ?_
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_inter, blockSites, cubeSites, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨hxS, hxp⟩, hEq⟩
    refine ⟨hxS, fun i => ?_⟩
    rw [childCoord_val hk hs0 hdiv j1 hj1 c' δ i]
    have h1 : ((x i).val / ℓ) / ℓ = (c' i).val := by
      rw [Nat.div_div_eq_div_mul, ← hsq]
      exact hxp i
    have h2 : ((x i).val / ℓ) % ℓ = (δ i).val := congr_arg Fin.val (congr_fun hEq i)
    rw [← h1, ← h2, Nat.div_add_mod']
  · rintro ⟨hxS, hxc⟩
    refine ⟨⟨hxS, fun i => ?_⟩, ?_⟩
    · conv_lhs => rw [hsq]
      rw [← Nat.div_div_eq_div_mul, hxc i,
        childCoord_val hk hs0 hdiv j1 hj1 c' δ i]
      exact mul_add_div_of_lt_p71 (δ i).isLt
    · ext i
      dsimp [whichChild]
      rw [hxc i, childCoord_val hk hs0 hdiv j1 hj1 c' δ i]
      exact mul_add_mod_of_lt_p71 (δ i).isLt

private lemma blockLabelOf_eq_of_children_const {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 2 ≤ k) (hs0 : 0 < s) (hdiv : levelSide s k ∣ L)
    {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1 / 16)
    (W : Finset (Torus d L))
    (j1 : Fin k) (hj1 : 0 < j1.val)
    (c' : Torus d (L / levelSide s (j1.val + 1)))
    (l₀ : BlockLabel) (hl₀ : l₀ = .e ∨ l₀ = .h)
    (hch : ∀ δ : Fin d → Fin (levelSide s ((prevLevel j1).val + 1)),
      blockLabelOf b W ⟨prevLevel j1, childCoord j1 c' δ⟩ = l₀) :
    blockLabelOf b W ⟨j1, c'⟩ = l₀ := by
  let j0 := prevLevel j1
  have hsum_tot : ((blockSites (⟨j1, c'⟩ : GridBlock d s k L)).card : ℝ) =
      ∑ δ : Fin d → Fin (levelSide s (j0.val + 1)),
        ((blockSites (⟨j0, childCoord j1 c' δ⟩ : GridBlock d s k L)).card : ℝ) := by
    have h := subset_blockSites_card_eq_sum_children hk hs0 hdiv j1 hj1 c' Finset.univ
    simp only [Finset.univ_inter] at h
    exact_mod_cast h
  have hsum_W : ((W ∩ blockSites (⟨j1, c'⟩ : GridBlock d s k L)).card : ℝ) =
      ∑ δ : Fin d → Fin (levelSide s (j0.val + 1)),
        ((W ∩ blockSites (⟨j0, childCoord j1 c' δ⟩ : GridBlock d s k L)).card : ℝ) := by
    have h := subset_blockSites_card_eq_sum_children hk hs0 hdiv j1 hj1 c' W
    exact_mod_cast h
  have hV_pos : ∀ δ : Fin d → Fin (levelSide s (j0.val + 1)),
      (0 : ℝ) < ((blockSites (⟨j0, childCoord j1 c' δ⟩ : GridBlock d s k L)).card : ℝ) := by
    intro δ
    letI : NeZero (L / levelSide s (j0.val + 1)) := hgrid j0
    have hne := cubeSites_nonempty_p71 (levelSide_pos_p71 hs0 _) (levelSide_dvd_L hk hdiv j0)
      (childCoord j1 c' δ)
    exact Nat.cast_pos.mpr hne.card_pos
  have hVp_pos : (0 : ℝ) < ((blockSites (⟨j1, c'⟩ : GridBlock d s k L)).card : ℝ) := by
    letI : NeZero (L / levelSide s (j1.val + 1)) := hgrid j1
    have hne := cubeSites_nonempty_p71 (levelSide_pos_p71 hs0 _) (levelSide_dvd_L hk hdiv j1) c'
    exact Nat.cast_pos.mpr hne.card_pos
  have hth_mono : levelThresh b (j0.val + 1) ≤ levelThresh b (j1.val + 1) :=
    levelThresh_mono_p71 hb0 (by dsimp [j0, prevLevel]; omega)
  have hth0_lt : levelThresh b (j0.val + 1) < 1 / 2 := levelThresh_lt_half hb0 hb1 _
  have hth1_lt : levelThresh b (j1.val + 1) < 1 / 2 := levelThresh_lt_half hb0 hb1 _
  rcases hl₀ with rfl | rfl
  · have hchild_le : ∀ δ : Fin d → Fin (levelSide s (j0.val + 1)),
        ((W ∩ blockSites (⟨j0, childCoord j1 c' δ⟩ : GridBlock d s k L)).card : ℝ) ≤
          levelThresh b (j0.val + 1) *
            ((blockSites (⟨j0, childCoord j1 c' δ⟩ : GridBlock d s k L)).card : ℝ) := by
      intro δ
      have hδ := hch δ
      unfold blockLabelOf at hδ
      dsimp only at hδ
      by_contra hlt
      have hnot : ¬ (((W ∩ blockSites (⟨j0, childCoord j1 c' δ⟩ : GridBlock d s k L)).card : ℝ) /
          ((blockSites (⟨j0, childCoord j1 c' δ⟩ : GridBlock d s k L)).card : ℝ) ≤
          levelThresh b (j0.val + 1)) := fun h => hlt ((div_le_iff₀ (hV_pos δ)).mp h)
      rw [if_neg hnot] at hδ
      split_ifs at hδ <;> cases hδ
    have htot_le : ((W ∩ blockSites (⟨j1, c'⟩ : GridBlock d s k L)).card : ℝ) ≤
        levelThresh b (j1.val + 1) *
          ((blockSites (⟨j1, c'⟩ : GridBlock d s k L)).card : ℝ) := by
      calc ((W ∩ blockSites (⟨j1, c'⟩ : GridBlock d s k L)).card : ℝ)
          ≤ ∑ δ, levelThresh b (j0.val + 1) *
              ((blockSites (⟨j0, childCoord j1 c' δ⟩ : GridBlock d s k L)).card : ℝ) := by
              rw [hsum_W]; exact Finset.sum_le_sum fun δ _ => hchild_le δ
        _ = levelThresh b (j0.val + 1) *
              ((blockSites (⟨j1, c'⟩ : GridBlock d s k L)).card : ℝ) := by
              rw [← Finset.mul_sum, ← hsum_tot]
        _ ≤ levelThresh b (j1.val + 1) *
              ((blockSites (⟨j1, c'⟩ : GridBlock d s k L)).card : ℝ) :=
              mul_le_mul_of_nonneg_right hth_mono hVp_pos.le
    unfold blockLabelOf
    dsimp only
    rw [if_pos ((div_le_iff₀ hVp_pos).mpr htot_le)]
  · have hchild_ge : ∀ δ : Fin d → Fin (levelSide s (j0.val + 1)),
        (1 - levelThresh b (j0.val + 1)) *
            ((blockSites (⟨j0, childCoord j1 c' δ⟩ : GridBlock d s k L)).card : ℝ) ≤
          ((W ∩ blockSites (⟨j0, childCoord j1 c' δ⟩ : GridBlock d s k L)).card : ℝ) := by
      intro δ
      have hδ := hch δ
      unfold blockLabelOf at hδ
      dsimp only at hδ
      by_cases hu1 : ((W ∩ blockSites (⟨j0, childCoord j1 c' δ⟩ : GridBlock d s k L)).card : ℝ) /
          ((blockSites (⟨j0, childCoord j1 c' δ⟩ : GridBlock d s k L)).card : ℝ) ≤
          levelThresh b (j0.val + 1)
      · rw [if_pos hu1] at hδ; cases hδ
      · rw [if_neg hu1] at hδ
        by_cases hu2 : 1 - levelThresh b (j0.val + 1) ≤
            ((W ∩ blockSites (⟨j0, childCoord j1 c' δ⟩ : GridBlock d s k L)).card : ℝ) /
            ((blockSites (⟨j0, childCoord j1 c' δ⟩ : GridBlock d s k L)).card : ℝ)
        · exact (le_div_iff₀ (hV_pos δ)).mp hu2
        · rw [if_neg hu2] at hδ; cases hδ
    have htot_ge : (1 - levelThresh b (j1.val + 1)) *
          ((blockSites (⟨j1, c'⟩ : GridBlock d s k L)).card : ℝ) ≤
        ((W ∩ blockSites (⟨j1, c'⟩ : GridBlock d s k L)).card : ℝ) := by
      calc (1 - levelThresh b (j1.val + 1)) *
            ((blockSites (⟨j1, c'⟩ : GridBlock d s k L)).card : ℝ)
          ≤ (1 - levelThresh b (j0.val + 1)) *
            ((blockSites (⟨j1, c'⟩ : GridBlock d s k L)).card : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) hVp_pos.le
        _ = ∑ δ, (1 - levelThresh b (j0.val + 1)) *
              ((blockSites (⟨j0, childCoord j1 c' δ⟩ : GridBlock d s k L)).card : ℝ) := by
              rw [← Finset.mul_sum, ← hsum_tot]
        _ ≤ ((W ∩ blockSites (⟨j1, c'⟩ : GridBlock d s k L)).card : ℝ) := by
              rw [hsum_W]; exact Finset.sum_le_sum fun δ _ => hchild_ge δ
    have hu_ge : 1 - levelThresh b (j1.val + 1) ≤
        ((W ∩ blockSites (⟨j1, c'⟩ : GridBlock d s k L)).card : ℝ) /
          ((blockSites (⟨j1, c'⟩ : GridBlock d s k L)).card : ℝ) :=
      (le_div_iff₀ hVp_pos).mpr htot_ge
    have hu_not_le : ¬ (((W ∩ blockSites (⟨j1, c'⟩ : GridBlock d s k L)).card : ℝ) /
        ((blockSites (⟨j1, c'⟩ : GridBlock d s k L)).card : ℝ) ≤
        levelThresh b (j1.val + 1)) := by
      linarith
    unfold blockLabelOf
    dsimp only
    rw [if_neg hu_not_le, if_pos hu_ge]

/-! #### Reading algorithm determinism, `pickedBlock`, and `splitsBefore` -/

private noncomputable def pickedBlock {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) (M : ℕ) (lbl : GridBlock d s k L → BlockLabel)
    (read : Finset (GridBlock d s k L)) : Option (GridBlock d s k L) :=
  letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk⟩
  letI := Classical.decPred fun B : GridBlock d s k L =>
    0 < B.1.val ∧ ¬ isDeepBlock read lbl B ∧ ∃ C ∈ blockChildren B, C ∉ read
  let r2Cands := read.filter fun B =>
    0 < B.1.val ∧ ¬ isDeepBlock read lbl B ∧ ∃ C ∈ blockChildren B, C ∉ read
  if h2 : r2Cands.Nonempty then
    some (pickFirstBlock r2Cands h2)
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
      some (pickFirstBlock r3Cands h3)
    else none

private lemma readingStep_eq_match_picked {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) (M : ℕ) (lbl : GridBlock d s k L → BlockLabel)
    (read : Finset (GridBlock d s k L)) :
    readingStep hk M lbl read =
      match pickedBlock hk M lbl read with
      | some B' => read ∪ blockChildren B'
      | none => read := by
  unfold readingStep pickedBlock
  dsimp only
  split_ifs <;> rfl

private lemma subset_readingStep {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) (M : ℕ) (lbl : GridBlock d s k L → BlockLabel)
    (read : Finset (GridBlock d s k L)) :
    read ⊆ readingStep hk M lbl read := by
  rw [readingStep_eq_match_picked]
  cases pickedBlock hk M lbl read with
  | none => exact Finset.Subset.refl _
  | some _ => exact Finset.subset_union_left

private lemma iterate_readingStep_mono {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) (M : ℕ) (lbl : GridBlock d s k L → BlockLabel)
    (S : Finset (GridBlock d s k L)) :
    ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ →
      (readingStep hk M lbl)^[t₁] S ⊆ (readingStep hk M lbl)^[t₂] S := by
  intro t₁ t₂ hle
  induction hle with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (subset_readingStep hk M lbl _)

private lemma pickFirstBlock_mem_p71 {d s k L : ℕ}
    (cands : Finset (GridBlock d s k L)) (h : cands.Nonempty) :
    pickFirstBlock cands h ∈ cands := by
  unfold pickFirstBlock
  exact (Classical.choose_spec (Finset.mem_image.mp (Finset.min'_mem _ _))).1

private lemma pickedBlock_spec {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 2 ≤ k) (hs0 : 0 < s) (hdiv : levelSide s k ∣ L)
    (hk0 : 0 < k) (M : ℕ) (lbl : GridBlock d s k L → BlockLabel)
    {read : Finset (GridBlock d s k L)} {B' : GridBlock d s k L}
    (hp : pickedBlock hk0 M lbl read = some B') :
    B' ∈ read ∧ 0 < B'.1.val ∧ ∃ C ∈ blockChildren B', C ∉ read := by
  unfold pickedBlock at hp
  dsimp only at hp
  split_ifs at hp with h2 h3
  · injection hp with hp'
    subst hp'
    have hmem := pickFirstBlock_mem_p71 _ h2
    simp only [Finset.mem_filter] at hmem
    exact ⟨hmem.1, hmem.2.1, hmem.2.2.2⟩
  · injection hp with hp'
    subst hp'
    have hmem := pickFirstBlock_mem_p71 _ h3
    simp only [Finset.mem_filter] at hmem
    have hdeep := hmem.2.1
    rcases blockChildren_nonempty_p71 hk hs0 hdiv _ hdeep.1 with ⟨C, hC⟩
    exact ⟨hmem.1, hdeep.1, C, hC, hdeep.2.2.2.1 C hC⟩

private lemma isDeepBlock_congr {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    {read : Finset (GridBlock d s k L)} {lbl₁ lbl₂ : GridBlock d s k L → BlockLabel}
    (h : ∀ B ∈ read, lbl₁ B = lbl₂ B) :
    isDeepBlock read lbl₁ = isDeepBlock read lbl₂ := by
  funext B
  apply propext
  unfold isDeepBlock
  constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩
  · refine ⟨h1, h2, ?_, h4, ?_⟩
    · rwa [← h B h2]
    · intro c' hnbr hc'
      rw [← h _ hc', ← h B h2]
      exact h5 c' hnbr hc'
  · refine ⟨h1, h2, ?_, h4, ?_⟩
    · rwa [h B h2]
    · intro c' hnbr hc'
      rw [h _ hc', h B h2]
      exact h5 c' hnbr hc'

private lemma cubeKindOf_congr {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) {read : Finset (GridBlock d s k L)}
    {lbl₁ lbl₂ : GridBlock d s k L → BlockLabel}
    (h : ∀ B ∈ read, lbl₁ B = lbl₂ B) :
    cubeKindOf hk read lbl₁ = cubeKindOf hk read lbl₂ := by
  funext q
  unfold cubeKindOf
  rw [isDeepBlock_congr h]
  dsimp only
  split_ifs with hB0 hanc
  · exact h _ hB0
  · have hch := Classical.choose_spec hanc
    simp only [Finset.mem_filter] at hch
    exact h _ hch.1
  · rfl

private lemma pickedBlock_congr {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) (M : ℕ) {read : Finset (GridBlock d s k L)}
    {lbl₁ lbl₂ : GridBlock d s k L → BlockLabel}
    (h : ∀ B ∈ read, lbl₁ B = lbl₂ B) :
    pickedBlock hk M lbl₁ read = pickedBlock hk M lbl₂ read := by
  unfold pickedBlock
  rw [isDeepBlock_congr h, cubeKindOf_congr hk h]

private lemma readingStep_congr {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) (M : ℕ) {read : Finset (GridBlock d s k L)}
    {lbl₁ lbl₂ : GridBlock d s k L → BlockLabel}
    (h : ∀ B ∈ read, lbl₁ B = lbl₂ B) :
    readingStep hk M lbl₁ read = readingStep hk M lbl₂ read := by
  rw [readingStep_eq_match_picked, readingStep_eq_match_picked, pickedBlock_congr hk M h]

private noncomputable def splitsBefore {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) (M : ℕ) (lbl : GridBlock d s k L → BlockLabel)
    (j1 : Fin k) : ℕ → List (Torus d (L / levelSide s (j1.val + 1)))
  | 0 => []
  | t + 1 =>
      let prev := splitsBefore hk M lbl j1 t
      let rd := (readingStep hk M lbl)^[t] (initialRead hk)
      match pickedBlock hk M lbl rd with
      | some ⟨jB, c'⟩ =>
          if h : jB = j1 then prev ++ [h ▸ c'] else prev
      | none => prev

private lemma splitsBefore_congr {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) (M : ℕ) {lbl₁ lbl₂ : GridBlock d s k L → BlockLabel}
    (j1 : Fin k) :
    ∀ (t : ℕ),
      (∀ u < t,
        (readingStep hk M lbl₁)^[u] (initialRead hk) =
          (readingStep hk M lbl₂)^[u] (initialRead hk) ∧
        ∀ B ∈ (readingStep hk M lbl₁)^[u] (initialRead hk), lbl₁ B = lbl₂ B) →
      splitsBefore hk M lbl₁ j1 t = splitsBefore hk M lbl₂ j1 t
  | 0, _ => rfl
  | t + 1, h => by
      have ih := splitsBefore_congr hk M j1 t (fun u hu => h u (Nat.lt_succ_of_lt hu))
      rcases h t (Nat.lt_succ_self t) with ⟨hrd, hlbl⟩
      simp only [splitsBefore]
      rw [ih, ← hrd, pickedBlock_congr hk M hlbl]

private lemma splitsBefore_children_subset {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) (M : ℕ) (lbl : GridBlock d s k L → BlockLabel) (j1 : Fin k) :
    ∀ (t : ℕ) {c' : Torus d (L / levelSide s (j1.val + 1))},
      c' ∈ splitsBefore hk M lbl j1 t →
      blockChildren (⟨j1, c'⟩ : GridBlock d s k L) ⊆
        (readingStep hk M lbl)^[t] (initialRead hk)
  | 0, _, hc => by simp [splitsBefore] at hc
  | t + 1, c', hc => by
      rw [Function.iterate_succ_apply']
      have hsub_next := subset_readingStep hk M lbl ((readingStep hk M lbl)^[t] (initialRead hk))
      simp only [splitsBefore] at hc
      cases hp : pickedBlock hk M lbl ((readingStep hk M lbl)^[t] (initialRead hk)) with
      | none =>
          rw [hp] at hc
          exact (splitsBefore_children_subset hk M lbl j1 t hc).trans hsub_next
      | some B' =>
          rcases B' with ⟨jB, cB⟩
          rw [hp] at hc
          dsimp only at hc
          split_ifs at hc with hEq
          · subst hEq
            simp only [List.mem_append, List.mem_singleton] at hc
            rcases hc with hprev | rfl
            · exact (splitsBefore_children_subset hk M lbl jB t hprev).trans hsub_next
            · rw [readingStep_eq_match_picked, hp]
              exact Finset.subset_union_right
          · exact (splitsBefore_children_subset hk M lbl j1 t hc).trans hsub_next

private lemma splitsBefore_nodup {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 2 ≤ k) (hs0 : 0 < s) (hdiv : levelSide s k ∣ L)
    (hk0 : 0 < k) (M : ℕ) (lbl : GridBlock d s k L → BlockLabel) (j1 : Fin k) :
    ∀ t : ℕ, (splitsBefore hk0 M lbl j1 t).Nodup
  | 0 => List.nodup_nil
  | t + 1 => by
      have ih := splitsBefore_nodup hk hs0 hdiv hk0 M lbl j1 t
      simp only [splitsBefore]
      cases hp : pickedBlock hk0 M lbl ((readingStep hk0 M lbl)^[t] (initialRead hk0)) with
      | none => exact ih
      | some B' =>
          rcases B' with ⟨jB, cB⟩
          dsimp only
          split_ifs with hEq
          · subst hEq
            dsimp only
            rw [List.nodup_append']
            refine ⟨ih, List.nodup_singleton _, List.disjoint_singleton.mpr ?_⟩
            intro hmem
            have hsub := splitsBefore_children_subset hk0 M lbl jB t hmem
            rcases (pickedBlock_spec hk hs0 hdiv hk0 M lbl hp).2.2 with ⟨C, hC, hCnot⟩
            exact hCnot (hsub hC)
          · exact ih

private lemma splitsBefore_getElem?_of_picked {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) (M : ℕ) (lbl : GridBlock d s k L → BlockLabel)
    (j1 : Fin k) {t : ℕ} {c' : Torus d (L / levelSide s (j1.val + 1))}
    (hp : pickedBlock hk M lbl ((readingStep hk M lbl)^[t] (initialRead hk)) =
      some (⟨j1, c'⟩ : GridBlock d s k L)) :
    ∀ {T : ℕ}, t < T →
      (splitsBefore hk M lbl j1 t).length < (splitsBefore hk M lbl j1 T).length ∧
      (splitsBefore hk M lbl j1 T)[(splitsBefore hk M lbl j1 t).length]? = some c' := by
  intro T hlt
  induction hlt with
  | refl =>
      simp only [splitsBefore, hp, ↓reduceDIte]
      refine ⟨by simp, ?_⟩
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
  | @step u _ ih =>
      rcases ih with ⟨hlen, hget⟩
      simp only [splitsBefore]
      cases hpu : pickedBlock hk M lbl ((readingStep hk M lbl)^[u] (initialRead hk)) with
      | none => exact ⟨hlen, hget⟩
      | some B' =>
          rcases B' with ⟨jB, cB⟩
          dsimp only
          split_ifs with hEq
          · refine ⟨by simp; omega, ?_⟩
            rw [List.getElem?_append_left hlen]
            exact hget
          · exact ⟨hlen, hget⟩

/-! #### Step 2 Case 1: Leaves with `badCoords lam jTop = ∅` -/

private def constLeaf {d s k L : ℕ}
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk0 : 0 < k) (l : BlockLabel) : Leaf d s k L :=
  ⟨initialRead hk0, fun B => if B ∈ initialRead hk0 then some l else none⟩

private lemma exists_topBlock_superset {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 2 ≤ k) (hs0 : 0 < s) (hdiv : levelSide s k ∣ L) (hk0 : 0 < k)
    (q : Torus d (L / levelSide s 1)) :
    let jTop : Fin k := ⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩
    ∃ c : Torus d (L / levelSide s (jTop.val + 1)),
      cubeSites L (levelSide s 1) q ⊆ blockSites (⟨jTop, c⟩ : GridBlock d s k L) := by
  let jTop : Fin k := ⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩
  let ℓ_k := levelSide s (jTop.val + 1)
  have hℓk_pos : 0 < ℓ_k := levelSide_pos_p71 hs0 _
  have hs1 : levelSide s 1 = s := rfl
  have hs_dvd_ℓk : s ∣ ℓ_k := s_dvd_levelSide s jTop.val
  have hℓk_dvd_L : ℓ_k ∣ L := levelSide_dvd_L hk hdiv jTop
  let r := ℓ_k / s
  have hsr : s * r = ℓ_k := Nat.mul_div_cancel' hs_dvd_ℓk
  have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd hℓk_pos hs_dvd_ℓk) hs0
  let c_q : Torus d (L / ℓ_k) := fun i => (((q i).val / r : ℕ) : ZMod (L / ℓ_k))
  refine ⟨c_q, ?_⟩
  have hLs : L / s = (L / ℓ_k) * r := by
    have hL : L = (L / ℓ_k) * ℓ_k := (Nat.div_mul_cancel hℓk_dvd_L).symm
    calc L / s = ((L / ℓ_k) * ℓ_k) / s := by rw [← hL]
      _ = ((L / ℓ_k) * (r * s)) / s := by rw [← hsr, mul_comm s r]
      _ = (((L / ℓ_k) * r) * s) / s := by rw [mul_assoc]
      _ = (L / ℓ_k) * r := Nat.mul_div_cancel _ hs0
  letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
  intro x hx
  simp only [blockSites, cubeSites, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  intro i
  have hqi : (q i).val < (L / ℓ_k) * r := by
    have h1 : L / levelSide s 1 = (L / ℓ_k) * r := by change L / s = _; exact hLs
    exact h1 ▸ ZMod.val_lt (q i)
  have hlt : (q i).val / r < L / ℓ_k := (Nat.div_lt_iff_lt_mul hr_pos).mpr hqi
  dsimp [c_q]
  rw [ZMod.val_natCast_of_lt hlt]
  have hx' := hx i
  change (x i).val / s = (q i).val at hx'
  rw [← hx', Nat.div_div_eq_div_mul, hsr]

private lemma lbl_eq_of_not_bad_step {d s k L M : ℕ} {b : ℝ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk0 : 0 < k) (W : Finset (Torus d L)) (j : Fin k)
    {c₁ c₂ : Torus d (L / levelSide s (j.val + 1))}
    (hc₁ : (⟨j, c₁⟩ : GridBlock d s k L) ∈ (leafOf hk0 M b W).read)
    (hc₂ : (⟨j, c₂⟩ : GridBlock d s k L) ∈ (leafOf hk0 M b W).read)
    (hnb : c₁ ∉ badCoords (leafOf hk0 M b W) j)
    (hstep : torusStep c₁ c₂) :
    blockLabelOf b W ⟨j, c₁⟩ = blockLabelOf b W ⟨j, c₂⟩ := by
  rcases hstep with rfl | hgn
  · rfl
  · by_contra hne
    apply hnb
    unfold badCoords
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hc₁, Or.inr ⟨c₂, hgn, hc₂, ?_⟩⟩
    change (⟨j, c₁⟩ : GridBlock d s k L) ∈ runReading hk0 M (blockLabelOf b W) at hc₁
    change (⟨j, c₂⟩ : GridBlock d s k L) ∈ runReading hk0 M (blockLabelOf b W) at hc₂
    simp only [leafOf, hc₁, hc₂, ↓reduceIte, ne_eq, Option.some.injEq]
    exact Ne.symm hne

private lemma lbl_ne_n_of_not_bad {d s k L M : ℕ} {b : ℝ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk0 : 0 < k) (W : Finset (Torus d L)) (j : Fin k)
    {c : Torus d (L / levelSide s (j.val + 1))}
    (hc : (⟨j, c⟩ : GridBlock d s k L) ∈ (leafOf hk0 M b W).read)
    (hnb : c ∉ badCoords (leafOf hk0 M b W) j) :
    blockLabelOf b W ⟨j, c⟩ = .e ∨ blockLabelOf b W ⟨j, c⟩ = .h := by
  cases hl : blockLabelOf b W ⟨j, c⟩ with
  | e => exact Or.inl rfl
  | h => exact Or.inr rfl
  | n =>
      exfalso
      apply hnb
      unfold badCoords
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hc, Or.inl ?_⟩
      change (⟨j, c⟩ : GridBlock d s k L) ∈ runReading hk0 M (blockLabelOf b W) at hc
      simp [leafOf, hc, hl]

private lemma leaf_mem_constLeaves_of_badTop_empty {d s k L M : ℕ} {b : ℝ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 2 ≤ k) (hs0 : 0 < s) (hdiv : levelSide s k ∣ L)
    (hk0 : 0 < k) (W : Finset (Torus d L))
    (hempty : badCoords (leafOf (s := s) hk0 M b W)
      ⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩ = ∅) :
    leafOf (s := s) hk0 M b W = constLeaf hk0 .e ∨ leafOf (s := s) hk0 M b W = constLeaf hk0 .h := by
  let jTop : Fin k := ⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩
  let lam := leafOf (s := s) hk0 M b W
  let lbl : GridBlock d s k L → BlockLabel := blockLabelOf b W
  let rd₀ := initialRead hk0 (d := d) (s := s) (L := L)
  have hmem_rd0 : ∀ c : Torus d (L / levelSide s (jTop.val + 1)),
      (⟨jTop, c⟩ : GridBlock d s k L) ∈ rd₀ := fun c => by
    simp [rd₀, initialRead, jTop]
  have hrd0_sub : rd₀ ⊆ lam.read := by
    change rd₀ ⊆ (readingStep hk0 M lbl)^[Fintype.card (GridBlock d s k L)] rd₀
    exact iterate_readingStep_mono hk0 M lbl rd₀ (Nat.zero_le _)
  letI : NeZero (L / levelSide s (jTop.val + 1)) := hgrid jTop
  let l₀ := lbl ⟨jTop, 0⟩
  have hl₀_eh : l₀ = .e ∨ l₀ = .h :=
    lbl_ne_n_of_not_bad hk0 W jTop (hrd0_sub (hmem_rd0 0)) (by
      change (0 : Torus d _) ∉ badCoords (leafOf (s := s) hk0 M b W) ⟨k - 1, _⟩
      rw [hempty]; simp)
  have hconst_top : ∀ c : Torus d (L / levelSide s (jTop.val + 1)),
      lbl ⟨jTop, c⟩ = l₀ := by
    intro c
    rcases exists_torus_path c 0 with ⟨r, p, hp0, hpr, hstep⟩
    have hpath := eq_along_path (step := torusStep) (fun z => z = (0 : Torus d _))
      (fun z => lbl ⟨jTop, z⟩) (fun _ => l₀)
      (fun z hz => by subst hz; rfl)
      (fun z w _ hzw => lbl_eq_of_not_bad_step hk0 W jTop
        (hrd0_sub (hmem_rd0 z)) (hrd0_sub (hmem_rd0 w)) (by
          change z ∉ badCoords (leafOf (s := s) hk0 M b W) ⟨k - 1, _⟩
          rw [hempty]; simp) hzw)
      (fun _ _ _ _ => rfl)
      p hpr hstep
    rwa [hp0] at hpath
  have hall_deep : ∀ B ∈ rd₀, isDeepBlock rd₀ lbl B := by
    intro B hB
    rcases B with ⟨jB, c⟩
    have hjB : jB = jTop := by
      simpa [rd₀, initialRead, jTop] using hB
    subst hjB
    refine ⟨by dsimp [jTop]; omega, hB, ?_, ?_, ?_⟩
    · rw [hconst_top c]; exact hl₀_eh
    · intro C hC hCrd
      rcases (mem_blockChildren_iff hk hs0 hdiv jTop (by dsimp [jTop]; omega) c C).mp hC with
        ⟨δ, rfl⟩
      have hjEq : prevLevel jTop = jTop := by
        simpa [rd₀, initialRead, jTop] using hCrd
      have hjVal := congr_arg Fin.val hjEq
      dsimp [prevLevel, jTop] at hjVal
      omega
    · intro c' _ _
      rw [hconst_top c', hconst_top c]
  have hkind_const : ∀ q : Torus d (L / levelSide s 1),
      cubeKindOf hk0 rd₀ lbl q = l₀ := by
    intro q
    unfold cubeKindOf
    have hB0_not : (⟨⟨0, hk0⟩, q⟩ : GridBlock d s k L) ∉ rd₀ := by
      intro hmem
      have hjEq : (⟨0, hk0⟩ : Fin k) = jTop := by
        simpa [rd₀, initialRead, jTop] using hmem
      have hjVal := congr_arg Fin.val hjEq
      dsimp [jTop] at hjVal
      omega
    rw [if_neg hB0_not]
    dsimp only
    rcases exists_topBlock_superset hk hs0 hdiv hk0 q with ⟨c_q, hc_q⟩
    letI := Classical.decPred fun B : GridBlock d s k L =>
      isDeepBlock rd₀ lbl B ∧ cubeSites L (levelSide s 1) q ⊆ blockSites B
    have hanc_ne : (rd₀.filter fun B =>
        isDeepBlock rd₀ lbl B ∧ cubeSites L (levelSide s 1) q ⊆ blockSites B).Nonempty := by
      refine ⟨⟨jTop, c_q⟩, ?_⟩
      simp only [Finset.mem_filter]
      exact ⟨hmem_rd0 c_q, hall_deep _ (hmem_rd0 c_q), hc_q⟩
    rw [dif_pos hanc_ne]
    have hch_mem : Classical.choose hanc_ne ∈ rd₀ := by
      have hsp := Classical.choose_spec hanc_ne
      simp only [Finset.mem_filter] at hsp
      exact hsp.1
    rcases hBch : Classical.choose hanc_ne with ⟨jB, cB⟩
    rw [hBch] at hch_mem
    have hjB : jB = jTop := by
      simpa [rd₀, initialRead, jTop] using hch_mem
    subst hjB
    exact hconst_top cB
  have hcontour_empty :
      letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
      contourCubes (cubeKindOf hk0 rd₀ lbl) = ∅ := by
    letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
    ext q
    simp only [contourCubes, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false]
    simp_rw [hkind_const]
    rcases hl₀_eh with h_e | h_h
    · simp [h_e]
    · simp [h_h]
  have hfixed : readingStep hk0 M lbl rd₀ = rd₀ := by
    unfold readingStep
    dsimp only
    split_ifs with h2 h3
    · rcases h2 with ⟨B, hB⟩
      simp only [Finset.mem_filter] at hB
      exact absurd (hall_deep B hB.1) hB.2.2.1
    · rcases h3 with ⟨B, hB⟩
      simp only [Finset.mem_filter] at hB
      rcases hB.2.2 with ⟨q, _, q', hq'C, _⟩
      rw [hcontour_empty] at hq'C
      simp at hq'C
    · rfl
  have hrd_eq : lam.read = rd₀ := by
    change (readingStep hk0 M lbl)^[Fintype.card (GridBlock d s k L)] rd₀ = rd₀
    exact Function.iterate_fixed hfixed _
  have hlam_eq : lam = constLeaf hk0 l₀ := by
    refine Leaf.ext hrd_eq ?_
    funext B
    dsimp only [lam, leafOf, constLeaf]
    have hrd_eq' : runReading hk0 M (blockLabelOf b W) = rd₀ := hrd_eq
    rw [hrd_eq']
    split_ifs with hB
    · rcases B with ⟨jB, cB⟩
      have hjB : jB = jTop := by
        simpa [rd₀, initialRead, jTop] using hB
      subst hjB
      exact congr_arg Option.some (hconst_top cB)
    · rfl
  rcases hl₀_eh with h_e | h_h
  · left; rw [← h_e]; exact hlam_eq
  · right; rw [← h_h]; exact hlam_eq

/-! #### Step 2 Case 2: Deterministic encoding and injectivity -/

private abbrev Idx (d s j n : ℕ) : Type :=
  Fin (3 ^ d * n) × (Fin d → Fin (levelSide s (j + 1)))

private noncomputable def topCode {d s k L : ℕ}
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk0 : 0 < k) (lam : Leaf d s k L) :
    Torus d (L / levelSide s ((⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩ : Fin k).val + 1)) →
      Option BlockLabel :=
  let jTop : Fin k := ⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩
  fun c => if c ∈ badCoords lam jTop then lam.label ⟨jTop, c⟩ else none

private noncomputable def subCode {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk0 : 0 < k) (M : ℕ) (lam : Leaf d s k L) (n : ℕ) :
    ∀ j : Fin (k - 1), Idx d s (prevLevel (succLevel j)).val n → Option BlockLabel :=
  let lbl : GridBlock d s k L → BlockLabel := fun B => (lam.label B).getD .n
  let fuel := Fintype.card (GridBlock d s k L)
  fun j ⟨r, δ⟩ =>
    let j1 := succLevel j
    let j0 := prevLevel j1
    match (splitsBefore hk0 M lbl j1 fuel)[r.val]? with
    | some c' =>
        let c := childCoord j1 c' δ
        if c ∈ badCoords lam j0 then lam.label ⟨j0, c⟩ else none
    | none => none

private lemma leaf_lbl_iterate_eq {d s k L M : ℕ} {b : ℝ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk0 : 0 < k) (W : Finset (Torus d L)) :
    let lam := leafOf hk0 M b W
    let lbl_lam : GridBlock d s k L → BlockLabel := fun B => (lam.label B).getD .n
    ∀ t ≤ Fintype.card (GridBlock d s k L),
      (readingStep hk0 M lbl_lam)^[t] (initialRead hk0) =
        (readingStep hk0 M (blockLabelOf b W))^[t] (initialRead hk0) ∧
      ∀ B ∈ (readingStep hk0 M (blockLabelOf b W))^[t] (initialRead hk0),
        lbl_lam B = blockLabelOf b W B := by
  intro lam lbl_lam t ht
  have hagree : ∀ (u : ℕ), u ≤ Fintype.card (GridBlock d s k L) →
      ∀ B ∈ (readingStep hk0 M (blockLabelOf b W))^[u] (initialRead hk0),
        lbl_lam B = blockLabelOf b W B := by
    intro u hu B hB
    have hmem : B ∈ runReading hk0 M (blockLabelOf b W) :=
      iterate_readingStep_mono hk0 M (blockLabelOf b W) (initialRead hk0) hu hB
    simp [lbl_lam, lam, leafOf, hmem]
  refine ⟨?_, hagree t ht⟩
  induction t with
  | zero => rfl
  | succ u ih =>
      have hu : u ≤ Fintype.card (GridBlock d s k L) := Nat.le_of_succ_le ht
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih hu]
      exact readingStep_congr hk0 M (hagree u hu)

private lemma splitsBefore_leaf_eq {d s k L M : ℕ} {b : ℝ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk0 : 0 < k) (W : Finset (Torus d L)) (j1 : Fin k)
    {t : ℕ} (ht : t ≤ Fintype.card (GridBlock d s k L)) :
    splitsBefore hk0 M (fun B => ((leafOf (s := s) hk0 M b W).label B).getD .n) j1 t =
      splitsBefore hk0 M (blockLabelOf b W) j1 t :=
  splitsBefore_congr hk0 M j1 t fun u hu => by
    have h := leaf_lbl_iterate_eq hk0 W (M := M) (b := b) u (Nat.le_trans (Nat.le_of_lt hu) ht)
    exact ⟨h.1, fun B hB => h.2 B (h.1 ▸ hB)⟩

private lemma card_subCode_support_le {d s k L M : ℕ} {b c_51 : ℝ}
    (hk : 2 ≤ k) (hb0 : 0 < b) (hb1 : b ≤ 1 / 16) (hM : 20 ≤ M) (hs : M + 2 ≤ s)
    (hc51 : 0 < c_51)
    [NeZero L] [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hdiv : levelSide s k ∣ L)
    (hk0 : 0 < k) (W : Finset (Torus d L))
    (h51_W : (∀ B ∈ (leafOf (s := s) hk0 M b W).read, (leafOf (s := s) hk0 M b W).label B = some .n →
        c_51 * levelGap b (B.1.val + 1) *
            (((levelSide s (B.1.val + 1) / s : ℕ) : ℝ) ^ (d - 1)) ≤
          (payCountIn hk0 (leafOf (s := s) hk0 M b W) (blockSites B) : ℝ)) ∧
      (∀ (j : Fin k) (c₁ c₂ : Torus d (L / levelSide s (j.val + 1))),
        gridNeighbor c₁ c₂ →
        (⟨j, c₁⟩ : GridBlock d s k L) ∈ (leafOf (s := s) hk0 M b W).read →
        (⟨j, c₂⟩ : GridBlock d s k L) ∈ (leafOf (s := s) hk0 M b W).read →
        (leafOf (s := s) hk0 M b W).label ⟨j, c₁⟩ = some .e →
        (leafOf (s := s) hk0 M b W).label ⟨j, c₂⟩ = some .h →
        ∀ (corner : Torus d (L / levelSide s (j.val + 1))),
          let cube2d : Finset (Torus d (L / levelSide s (j.val + 1))) :=
            (Finset.univ : Finset (Fin d → Fin 2)).image fun δ i =>
              corner i + ((δ i).val : ZMod (L / levelSide s (j.val + 1)))
          c₁ ∈ cube2d → c₂ ∈ cube2d →
          let B0 : Finset (Torus d L) := cube2d.biUnion fun c' => blockSites ⟨j, c'⟩
          c_51 * (((levelSide s (j.val + 1) / s : ℕ) : ℝ) ^ (d - 1)) ≤
            (payCountIn hk0 (leafOf (s := s) hk0 M b W) B0 : ℝ)))
    (j : Fin (k - 1)) :
    let lam := leafOf (s := s) hk0 M b W
    let n := payCount hk0 lam
    (Finset.univ.filter (fun p => subCode hk0 M lam n j p ≠ none)).card ≤
      ⌊cBad d b s c_51 (prevLevel (succLevel j)).val * (n : ℝ)⌋₊ := by
  have hs0 : 0 < s := by omega
  let lam := leafOf (s := s) hk0 M b W
  let n := payCount hk0 lam
  let j1 := succLevel j
  let j0 := prevLevel j1
  have hj1_pos : 0 < j1.val := by dsimp [j1, succLevel]; omega
  let lbl : GridBlock d s k L → BlockLabel := fun B => (lam.label B).getD .n
  let fuel := Fintype.card (GridBlock d s k L)
  let L_j := splitsBefore hk0 M lbl j1 fuel
  let supp := Finset.univ.filter (fun p : Idx d s j0.val n => subCode hk0 M lam n j p ≠ none)
  letI : NeZero (L / levelSide s (j0.val + 1)) := hgrid j0
  let toBad (p : Idx d s j0.val n) : Torus d (L / levelSide s (j0.val + 1)) :=
    match L_j[p.1.val]? with
    | some c' => childCoord j1 c' p.2
    | none => 0
  have hmaps : Set.MapsTo toBad (supp : Set (Idx d s j0.val n))
      (badCoords lam j0 : Set (Torus d (L / levelSide s (j0.val + 1)))) := by
    intro ⟨r, δ⟩ hp
    simp only [Finset.mem_coe, supp, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    change (match L_j[r.val]? with
      | some c' => if childCoord j1 c' δ ∈ badCoords lam j0 then lam.label ⟨j0, childCoord j1 c' δ⟩ else none
      | none => none) ≠ none at hp
    dsimp only [toBad]
    cases hget : L_j[r.val]? with
    | none =>
        rw [hget] at hp
        exact absurd rfl hp
    | some c' =>
        rw [hget] at hp
        dsimp only at hp ⊢
        by_contra hnb
        have hnb' : childCoord j1 c' δ ∉ badCoords lam j0 := by simpa [toBad, hget] using hnb
        simp only [hnb', ↓reduceIte] at hp
        exact hp rfl
  have hnd : L_j.Nodup := by
    dsimp [L_j, lbl, fuel]
    rw [splitsBefore_leaf_eq hk0 W j1 le_rfl]
    exact splitsBefore_nodup hk hs0 hdiv hk0 M (blockLabelOf b W) j1 _
  have hinj : (supp : Set (Idx d s j0.val n)).InjOn toBad := by
    intro ⟨r₁, δ₁⟩ hp₁ ⟨r₂, δ₂⟩ hp₂ hEq
    simp only [Finset.mem_coe, supp, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    change (match L_j[r₁.val]? with
      | some c' => if childCoord j1 c' δ₁ ∈ badCoords lam j0 then lam.label ⟨j0, childCoord j1 c' δ₁⟩ else none
      | none => none) ≠ none at hp₁
    change (match L_j[r₂.val]? with
      | some c' => if childCoord j1 c' δ₂ ∈ badCoords lam j0 then lam.label ⟨j0, childCoord j1 c' δ₂⟩ else none
      | none => none) ≠ none at hp₂
    dsimp only [toBad] at hEq
    cases hg₁ : L_j[r₁.val]? with
    | none => rw [hg₁] at hp₁; exact absurd rfl hp₁
    | some c'₁ =>
        cases hg₂ : L_j[r₂.val]? with
        | none => rw [hg₂] at hp₂; exact absurd rfl hp₂
        | some c'₂ =>
            rw [hg₁, hg₂] at hEq
            dsimp only at hEq
            rcases childCoord_inj hk hs0 hdiv j1 hj1_pos hEq with ⟨hc', hδ⟩
            subst hc'
            subst hδ
            rcases List.getElem?_eq_some_iff.mp hg₁ with ⟨hl₁, he₁⟩
            rcases List.getElem?_eq_some_iff.mp hg₂ with ⟨hl₂, he₂⟩
            have hr_val : r₁.val = r₂.val :=
              hnd.getElem_inj_iff.mp (he₁.trans he₂.symm)
            exact Prod.ext (Fin.ext hr_val) rfl
  have hcard1 : supp.card ≤ (badCoords lam j0).card :=
    Finset.card_le_card_of_injOn toBad hmaps hinj
  have hcard2 : ((badCoords lam j0).card : ℝ) ≤ cBad d b s c_51 j0.val * (n : ℝ) :=
    card_badCoords_le hk hb0 hb1 hM hs hc51 hdiv hk0 W h51_W.1 h51_W.2 j0
  exact Nat.le_floor ((Nat.cast_le.mpr hcard1).trans hcard2)

private lemma subCode_injOn_leaves {d s k L M : ℕ} {b : ℝ}
    (hk : 2 ≤ k) (hb0 : 0 < b) (hb1 : b ≤ 1 / 16) (hs0 : 0 < s)
    [NeZero L] [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hdiv : levelSide s k ∣ L) (hk0 : 0 < k)
    (W₁ W₂ : Finset (Torus d L))
    (h51_split₁ : ∀ B' : GridBlock d s k L,
      0 < B'.1.val → (∀ C ∈ blockChildren B', C ∈ (leafOf (s := s) hk0 M b W₁).read) →
      1 ≤ payCountIn hk0 (leafOf (s := s) hk0 M b W₁) (blockNeighborhood B'))
    (h51_split₂ : ∀ B' : GridBlock d s k L,
      0 < B'.1.val → (∀ C ∈ blockChildren B', C ∈ (leafOf (s := s) hk0 M b W₂).read) →
      1 ≤ payCountIn hk0 (leafOf (s := s) hk0 M b W₂) (blockNeighborhood B'))
    (hne₁ : (badCoords (leafOf (s := s) hk0 M b W₁)
      ⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩).Nonempty)
    {n : ℕ}
    (hn₁ : payCount hk0 (leafOf (s := s) hk0 M b W₁) = n)
    (hn₂ : payCount hk0 (leafOf (s := s) hk0 M b W₂) = n)
    (htop : topCode hk0 (leafOf (s := s) hk0 M b W₁) = topCode hk0 (leafOf (s := s) hk0 M b W₂))
    (hsub : subCode hk0 M (leafOf (s := s) hk0 M b W₁) n = subCode hk0 M (leafOf (s := s) hk0 M b W₂) n) :
    leafOf (s := s) hk0 M b W₁ = leafOf (s := s) hk0 M b W₂ := by
  let lam₁ := leafOf (s := s) hk0 M b W₁
  let lam₂ := leafOf (s := s) hk0 M b W₂
  let lbl₁ : GridBlock d s k L → BlockLabel := blockLabelOf b W₁
  let lbl₂ : GridBlock d s k L → BlockLabel := blockLabelOf b W₂
  let jTop : Fin k := ⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩
  let fuel := Fintype.card (GridBlock d s k L)
  have hrd0_sub₁ : initialRead hk0 ⊆ lam₁.read :=
    iterate_readingStep_mono hk0 M lbl₁ (initialRead hk0) (Nat.zero_le fuel)
  have hrd0_sub₂ : initialRead hk0 ⊆ lam₂.read :=
    iterate_readingStep_mono hk0 M lbl₂ (initialRead hk0) (Nat.zero_le fuel)
  have hmem_rd0 : ∀ c : Torus d (L / levelSide s (jTop.val + 1)),
      (⟨jTop, c⟩ : GridBlock d s k L) ∈ initialRead hk0 := fun c => by
    simp [initialRead, jTop]
  have hbad_top_eq : badCoords lam₁ jTop = badCoords lam₂ jTop := by
    ext c
    have hc := congr_fun htop c
    unfold topCode at hc
    dsimp only at hc
    have hl1 : lam₁.label ⟨jTop, c⟩ = some (lbl₁ ⟨jTop, c⟩) := by
      have hm1 : (⟨jTop, c⟩ : GridBlock d s k L) ∈ runReading hk0 M (blockLabelOf b W₁) :=
        hrd0_sub₁ (hmem_rd0 c)
      simp [lam₁, leafOf, hm1, lbl₁]
    have hl2 : lam₂.label ⟨jTop, c⟩ = some (lbl₂ ⟨jTop, c⟩) := by
      have hm2 : (⟨jTop, c⟩ : GridBlock d s k L) ∈ runReading hk0 M (blockLabelOf b W₂) :=
        hrd0_sub₂ (hmem_rd0 c)
      simp [lam₂, leafOf, hm2, lbl₂]
    change (if c ∈ badCoords lam₁ jTop then lam₁.label ⟨jTop, c⟩ else none) =
      (if c ∈ badCoords lam₂ jTop then lam₂.label ⟨jTop, c⟩ else none) at hc
    rw [hl1, hl2] at hc
    by_cases h1 : c ∈ badCoords lam₁ jTop <;> by_cases h2 : c ∈ badCoords lam₂ jTop <;>
      simp [h1, h2] at hc ⊢
  have hbad_top_lbl : ∀ c ∈ badCoords lam₁ jTop, lbl₁ ⟨jTop, c⟩ = lbl₂ ⟨jTop, c⟩ := by
    intro c hc1
    have hc2 : c ∈ badCoords lam₂ jTop := hbad_top_eq ▸ hc1
    have hc := congr_fun htop c
    unfold topCode at hc
    dsimp only at hc
    have hl1 : lam₁.label ⟨jTop, c⟩ = some (lbl₁ ⟨jTop, c⟩) := by
      have hm1 : (⟨jTop, c⟩ : GridBlock d s k L) ∈ runReading hk0 M (blockLabelOf b W₁) :=
        hrd0_sub₁ (hmem_rd0 c)
      simp [lam₁, leafOf, hm1, lbl₁]
    have hl2 : lam₂.label ⟨jTop, c⟩ = some (lbl₂ ⟨jTop, c⟩) := by
      have hm2 : (⟨jTop, c⟩ : GridBlock d s k L) ∈ runReading hk0 M (blockLabelOf b W₂) :=
        hrd0_sub₂ (hmem_rd0 c)
      simp [lam₂, leafOf, hm2, lbl₂]
    change (if c ∈ badCoords lam₁ jTop then lam₁.label ⟨jTop, c⟩ else none) =
      (if c ∈ badCoords lam₂ jTop then lam₂.label ⟨jTop, c⟩ else none) at hc
    rw [if_pos hc1, if_pos hc2, hl1, hl2] at hc
    exact Option.some.inj hc
  have hbase_top : ∀ B ∈ (initialRead hk0 : Finset (GridBlock d s k L)), lbl₁ B = lbl₂ B := by
    intro B hB
    rcases B with ⟨jB, c⟩
    have hjB : jB = jTop := by
      simpa [initialRead, jTop] using hB
    subst hjB
    rcases hne₁ with ⟨c₀, hc₀⟩
    letI : NeZero (L / levelSide s (jTop.val + 1)) := hgrid jTop
    rcases exists_torus_path c c₀ with ⟨r, p, hp0, hpr, hstep⟩
    have hpath := eq_along_path (step := torusStep)
      (fun z => z ∈ badCoords lam₁ jTop)
      (fun z => lbl₁ ⟨jTop, z⟩) (fun z => lbl₂ ⟨jTop, z⟩)
      hbad_top_lbl
      (fun z w hnz hzw => lbl_eq_of_not_bad_step hk0 W₁ jTop
        (hrd0_sub₁ (hmem_rd0 z)) (hrd0_sub₁ (hmem_rd0 w)) hnz hzw)
      (fun z w hnz hzw => lbl_eq_of_not_bad_step hk0 W₂ jTop
        (hrd0_sub₂ (hmem_rd0 z)) (hrd0_sub₂ (hmem_rd0 w)) (hbad_top_eq ▸ hnz) hzw)
      p (hpr.symm ▸ hc₀) hstep
    rwa [hp0] at hpath
  have hlen_le₁ : ∀ (j1 : Fin k), 0 < j1.val →
      (splitsBefore hk0 M lbl₁ j1 fuel).length ≤ 3 ^ d * n := by
    intro j1 hj1
    have hnd := splitsBefore_nodup hk hs0 hdiv hk0 M lbl₁ j1 fuel
    have hmem_sp : ∀ c' ∈ splitsBefore hk0 M lbl₁ j1 fuel, c' ∈ splitCoords lam₁ j1 := by
      intro c' hc'
      simp only [splitCoords, Finset.mem_filter, Finset.mem_univ, true_and]
      exact splitsBefore_children_subset hk0 M lbl₁ j1 fuel hc'
    calc (splitsBefore hk0 M lbl₁ j1 fuel).length
        ≤ (splitCoords lam₁ j1).card := nodup_length_le_card hnd hmem_sp
      _ ≤ 3 ^ d * payCount hk0 lam₁ :=
          card_splitCoords_le hk hs0 hdiv hk0 lam₁ h51_split₁ j1 hj1
      _ = 3 ^ d * n := by rw [hn₁]
  have hlen_le₂ : ∀ (j1 : Fin k), 0 < j1.val →
      (splitsBefore hk0 M lbl₂ j1 fuel).length ≤ 3 ^ d * n := by
    intro j1 hj1
    have hnd := splitsBefore_nodup hk hs0 hdiv hk0 M lbl₂ j1 fuel
    have hmem_sp : ∀ c' ∈ splitsBefore hk0 M lbl₂ j1 fuel, c' ∈ splitCoords lam₂ j1 := by
      intro c' hc'
      simp only [splitCoords, Finset.mem_filter, Finset.mem_univ, true_and]
      exact splitsBefore_children_subset hk0 M lbl₂ j1 fuel hc'
    calc (splitsBefore hk0 M lbl₂ j1 fuel).length
        ≤ (splitCoords lam₂ j1).card := nodup_length_le_card hnd hmem_sp
      _ ≤ 3 ^ d * payCount hk0 lam₂ :=
          card_splitCoords_le hk hs0 hdiv hk0 lam₂ h51_split₂ j1 hj1
      _ = 3 ^ d * n := by rw [hn₂]
  have hind : ∀ t ≤ fuel,
      (∀ u ≤ t,
        (readingStep hk0 M lbl₁)^[u] (initialRead hk0) =
          (readingStep hk0 M lbl₂)^[u] (initialRead hk0) ∧
        ∀ B ∈ (readingStep hk0 M lbl₁)^[u] (initialRead hk0), lbl₁ B = lbl₂ B) := by
    intro t
    induction t with
    | zero =>
        intro _ u hu
        obtain rfl : u = 0 := by omega
        exact ⟨rfl, hbase_top⟩
    | succ t ih =>
        intro ht1
        have ht_lt : t < fuel := ht1
        have hprev := ih (Nat.le_of_lt ht_lt)
        intro u hu
        rcases Nat.lt_or_eq_of_le hu with hu_lt | rfl
        · exact hprev u (Nat.le_of_lt_succ hu_lt)
        · rcases hprev t le_rfl with ⟨hrd_t, hlbl_t⟩
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          have hrd_t1 : readingStep hk0 M lbl₁ ((readingStep hk0 M lbl₁)^[t] (initialRead hk0)) =
              readingStep hk0 M lbl₂ ((readingStep hk0 M lbl₂)^[t] (initialRead hk0)) := by
            rw [← hrd_t]
            exact readingStep_congr hk0 M hlbl_t
          refine ⟨hrd_t1, ?_⟩
          rw [readingStep_eq_match_picked]
          cases hp₁ : pickedBlock hk0 M lbl₁ ((readingStep hk0 M lbl₁)^[t] (initialRead hk0)) with
          | none =>
              exact hlbl_t
          | some B' =>
              have hp₂ : pickedBlock hk0 M lbl₂ ((readingStep hk0 M lbl₂)^[t] (initialRead hk0)) =
                  some B' := by
                rw [← hrd_t, ← pickedBlock_congr hk0 M hlbl_t, hp₁]
              rcases pickedBlock_spec hk hs0 hdiv hk0 M lbl₁ hp₁ with ⟨hB'_rd, hB'_pos, _⟩
              rcases B' with ⟨⟨jv, hjv⟩, c'⟩
              dsimp only at hB'_pos
              obtain ⟨jm, rfl⟩ : ∃ jm, jv = jm + 1 := ⟨jv - 1, by omega⟩
              let j : Fin (k - 1) := ⟨jm, by omega⟩
              let j1 := succLevel j
              let j0 := prevLevel j1
              have hsp_t : splitsBefore hk0 M lbl₁ j1 t = splitsBefore hk0 M lbl₂ j1 t :=
                splitsBefore_congr hk0 M j1 t fun u hu => hprev u (Nat.le_of_lt hu)
              let r_nat := (splitsBefore hk0 M lbl₁ j1 t).length
              rcases splitsBefore_getElem?_of_picked hk0 M lbl₁ j1 hp₁ ht_lt with
                ⟨hr_lt₁, hget₁⟩
              rcases splitsBefore_getElem?_of_picked hk0 M lbl₂ j1 hp₂ ht_lt with
                ⟨_, hget₂⟩
              rw [← hsp_t] at hget₂
              have hr_bound : r_nat < 3 ^ d * n :=
                Nat.lt_of_lt_of_le hr_lt₁ (hlen_le₁ j1 hB'_pos)
              let r : Fin (3 ^ d * n) := ⟨r_nat, hr_bound⟩
              have hch_rd₁ : ∀ δ : Fin d → Fin (levelSide s (j0.val + 1)),
                  (⟨j0, childCoord j1 c' δ⟩ : GridBlock d s k L) ∈ lam₁.read := by
                intro δ
                have hmem_ch : (⟨j0, childCoord j1 c' δ⟩ : GridBlock d s k L) ∈
                    blockChildren (⟨j1, c'⟩ : GridBlock d s k L) :=
                  (mem_blockChildren_iff hk hs0 hdiv j1 hB'_pos c' _).mpr ⟨δ, rfl⟩
                have hmem_t1 : (⟨j0, childCoord j1 c' δ⟩ : GridBlock d s k L) ∈
                    (readingStep hk0 M lbl₁)^[t + 1] (initialRead hk0) := by
                  rw [Function.iterate_succ_apply', readingStep_eq_match_picked, hp₁]
                  exact Finset.mem_union_right _ hmem_ch
                exact iterate_readingStep_mono hk0 M lbl₁ (initialRead hk0) ht1 hmem_t1
              have hch_rd₂ : ∀ δ : Fin d → Fin (levelSide s (j0.val + 1)),
                  (⟨j0, childCoord j1 c' δ⟩ : GridBlock d s k L) ∈ lam₂.read := by
                intro δ
                have hmem_ch : (⟨j0, childCoord j1 c' δ⟩ : GridBlock d s k L) ∈
                    blockChildren (⟨j1, c'⟩ : GridBlock d s k L) :=
                  (mem_blockChildren_iff hk hs0 hdiv j1 hB'_pos c' _).mpr ⟨δ, rfl⟩
                have hmem_t1 : (⟨j0, childCoord j1 c' δ⟩ : GridBlock d s k L) ∈
                    (readingStep hk0 M lbl₂)^[t + 1] (initialRead hk0) := by
                  rw [Function.iterate_succ_apply', readingStep_eq_match_picked, hp₂]
                  exact Finset.mem_union_right _ hmem_ch
                exact iterate_readingStep_mono hk0 M lbl₂ (initialRead hk0) ht1 hmem_t1
              have hcode_eq : ∀ δ : Fin d → Fin (levelSide s (j0.val + 1)),
                  (if childCoord j1 c' δ ∈ badCoords lam₁ j0 then
                    some (lbl₁ ⟨j0, childCoord j1 c' δ⟩) else none) =
                  (if childCoord j1 c' δ ∈ badCoords lam₂ j0 then
                    some (lbl₂ ⟨j0, childCoord j1 c' δ⟩) else none) := by
                intro δ
                have hsc := congr_fun (congr_fun hsub j) ⟨r, δ⟩
                unfold subCode at hsc
                dsimp only at hsc
                rw [splitsBefore_leaf_eq hk0 W₁ j1 le_rfl,
                  splitsBefore_leaf_eq hk0 W₂ j1 le_rfl] at hsc
                change (match (splitsBefore hk0 M lbl₁ j1 fuel)[r_nat]? with
                    | some c'' =>
                        if childCoord j1 c'' δ ∈ badCoords lam₁ j0 then
                          lam₁.label ⟨j0, childCoord j1 c'' δ⟩
                        else none
                    | none => none) =
                  (match (splitsBefore hk0 M lbl₂ j1 fuel)[r_nat]? with
                    | some c'' =>
                        if childCoord j1 c'' δ ∈ badCoords lam₂ j0 then
                          lam₂.label ⟨j0, childCoord j1 c'' δ⟩
                        else none
                    | none => none) at hsc
                rw [hget₁, hget₂] at hsc
                dsimp only at hsc
                have hl1 : lam₁.label ⟨j0, childCoord j1 c' δ⟩ =
                    some (lbl₁ ⟨j0, childCoord j1 c' δ⟩) := by
                  have hm1 : (⟨j0, childCoord j1 c' δ⟩ : GridBlock d s k L) ∈
                      runReading hk0 M (blockLabelOf b W₁) := hch_rd₁ δ
                  simp [lam₁, leafOf, hm1, lbl₁]
                have hl2 : lam₂.label ⟨j0, childCoord j1 c' δ⟩ =
                    some (lbl₂ ⟨j0, childCoord j1 c' δ⟩) := by
                  have hm2 : (⟨j0, childCoord j1 c' δ⟩ : GridBlock d s k L) ∈
                      runReading hk0 M (blockLabelOf b W₂) := hch_rd₂ δ
                  simp [lam₂, leafOf, hm2, lbl₂]
                rwa [hl1, hl2] at hsc
              have hch_bad_iff : ∀ δ : Fin d → Fin (levelSide s (j0.val + 1)),
                  childCoord j1 c' δ ∈ badCoords lam₁ j0 ↔
                    childCoord j1 c' δ ∈ badCoords lam₂ j0 := by
                intro δ
                have hce := hcode_eq δ
                by_cases h1 : childCoord j1 c' δ ∈ badCoords lam₁ j0 <;>
                  by_cases h2 : childCoord j1 c' δ ∈ badCoords lam₂ j0 <;>
                  simp [h1, h2] at hce ⊢
              have hch_bad_lbl : ∀ δ : Fin d → Fin (levelSide s (j0.val + 1)),
                  childCoord j1 c' δ ∈ badCoords lam₁ j0 →
                  lbl₁ ⟨j0, childCoord j1 c' δ⟩ = lbl₂ ⟨j0, childCoord j1 c' δ⟩ := by
                intro δ h1
                have h2 := (hch_bad_iff δ).mp h1
                have hce := hcode_eq δ
                rw [if_pos h1, if_pos h2] at hce
                exact Option.some.inj hce
              have hℓ0_pos : 0 < levelSide s (j0.val + 1) := levelSide_pos_p71 hs0 _
              have hch_all_eq : ∀ δ : Fin d → Fin (levelSide s (j0.val + 1)),
                  lbl₁ ⟨j0, childCoord j1 c' δ⟩ = lbl₂ ⟨j0, childCoord j1 c' δ⟩ := by
                by_cases h_ex : ∃ δ₀ : Fin d → Fin (levelSide s (j0.val + 1)),
                    childCoord j1 c' δ₀ ∈ badCoords lam₁ j0
                · rcases h_ex with ⟨δ₀, hδ₀⟩
                  intro δ
                  rcases exists_finbox_path hℓ0_pos δ δ₀ with ⟨len, p, hp0, hplen, hstep⟩
                  have hpath := eq_along_path (step := finboxStep)
                    (fun z => childCoord j1 c' z ∈ badCoords lam₁ j0)
                    (fun z => lbl₁ ⟨j0, childCoord j1 c' z⟩)
                    (fun z => lbl₂ ⟨j0, childCoord j1 c' z⟩)
                    hch_bad_lbl
                    (fun z w hnz hzw => lbl_eq_of_not_bad_step hk0 W₁ j0
                      (hch_rd₁ z) (hch_rd₁ w) hnz (torusStep_childCoord j1 c' hzw))
                    (fun z w hnz hzw => lbl_eq_of_not_bad_step hk0 W₂ j0
                      (hch_rd₂ z) (hch_rd₂ w)
                      (fun h2 => hnz ((hch_bad_iff z).mpr h2))
                      (torusStep_childCoord j1 c' hzw))
                    p (hplen.symm ▸ hδ₀) hstep
                  rwa [hp0] at hpath
                · push_neg at h_ex
                  let δ₀ : Fin d → Fin (levelSide s (j0.val + 1)) := fun _ => ⟨0, hℓ0_pos⟩
                  have hconst₁ : ∀ δ : Fin d → Fin (levelSide s (j0.val + 1)),
                      lbl₁ ⟨j0, childCoord j1 c' δ⟩ = lbl₁ ⟨j0, childCoord j1 c' δ₀⟩ := by
                    intro δ
                    rcases exists_finbox_path hℓ0_pos δ δ₀ with ⟨len, p, hp0, hplen, hstep⟩
                    have hpath := eq_along_path (step := finboxStep)
                      (fun z => z = δ₀)
                      (fun z => lbl₁ ⟨j0, childCoord j1 c' z⟩)
                      (fun _ => lbl₁ ⟨j0, childCoord j1 c' δ₀⟩)
                      (fun z hz => by subst hz; rfl)
                      (fun z w _ hzw => lbl_eq_of_not_bad_step hk0 W₁ j0
                        (hch_rd₁ z) (hch_rd₁ w) (h_ex z) (torusStep_childCoord j1 c' hzw))
                      (fun _ _ _ _ => rfl)
                      p hplen hstep
                    rwa [hp0] at hpath
                  have hconst₂ : ∀ δ : Fin d → Fin (levelSide s (j0.val + 1)),
                      lbl₂ ⟨j0, childCoord j1 c' δ⟩ = lbl₂ ⟨j0, childCoord j1 c' δ₀⟩ := by
                    intro δ
                    rcases exists_finbox_path hℓ0_pos δ δ₀ with ⟨len, p, hp0, hplen, hstep⟩
                    have hpath := eq_along_path (step := finboxStep)
                      (fun z => z = δ₀)
                      (fun z => lbl₂ ⟨j0, childCoord j1 c' z⟩)
                      (fun _ => lbl₂ ⟨j0, childCoord j1 c' δ₀⟩)
                      (fun z hz => by subst hz; rfl)
                      (fun z w _ hzw => lbl_eq_of_not_bad_step hk0 W₂ j0
                        (hch_rd₂ z) (hch_rd₂ w)
                        (fun h2 => h_ex z ((hch_bad_iff z).mpr h2))
                        (torusStep_childCoord j1 c' hzw))
                      (fun _ _ _ _ => rfl)
                      p hplen hstep
                    rwa [hp0] at hpath
                  have hl₁_eh : lbl₁ ⟨j0, childCoord j1 c' δ₀⟩ = .e ∨
                      lbl₁ ⟨j0, childCoord j1 c' δ₀⟩ = .h :=
                    lbl_ne_n_of_not_bad hk0 W₁ j0 (hch_rd₁ δ₀) (h_ex δ₀)
                  have hl₂_eh : lbl₂ ⟨j0, childCoord j1 c' δ₀⟩ = .e ∨
                      lbl₂ ⟨j0, childCoord j1 c' δ₀⟩ = .h :=
                    lbl_ne_n_of_not_bad hk0 W₂ j0 (hch_rd₂ δ₀)
                      (fun h2 => h_ex δ₀ ((hch_bad_iff δ₀).mpr h2))
                  have hpar₁ : lbl₁ ⟨j1, c'⟩ = lbl₁ ⟨j0, childCoord j1 c' δ₀⟩ :=
                    blockLabelOf_eq_of_children_const hk hs0 hdiv hb0 hb1 W₁ j1 hB'_pos c'
                      _ hl₁_eh hconst₁
                  have hpar₂ : lbl₂ ⟨j1, c'⟩ = lbl₂ ⟨j0, childCoord j1 c' δ₀⟩ :=
                    blockLabelOf_eq_of_children_const hk hs0 hdiv hb0 hb1 W₂ j1 hB'_pos c'
                      _ hl₂_eh hconst₂
                  have hpar_eq : lbl₁ ⟨j1, c'⟩ = lbl₂ ⟨j1, c'⟩ := hlbl_t _ hB'_rd
                  intro δ
                  rw [hconst₁ δ, ← hpar₁, hpar_eq, hpar₂, ← hconst₂ δ]
              intro B hB
              rcases Finset.mem_union.mp hB with hBin | hBch
              · exact hlbl_t B hBin
              · rcases (mem_blockChildren_iff hk hs0 hdiv j1 hB'_pos c' B).mp hBch with ⟨δ, rfl⟩
                exact hch_all_eq δ
  rcases hind fuel le_rfl fuel le_rfl with ⟨hrd_f, hlbl_f⟩
  refine Leaf.ext hrd_f ?_
  funext B
  dsimp only [lam₁, lam₂, leafOf]
  change (if B ∈ (readingStep hk0 M lbl₁)^[fuel] (initialRead hk0) then some (lbl₁ B) else none) =
    (if B ∈ (readingStep hk0 M lbl₂)^[fuel] (initialRead hk0) then some (lbl₂ B) else none)
  by_cases h1 : B ∈ (readingStep hk0 M lbl₁)^[fuel] (initialRead hk0)
  · have h2 : B ∈ (readingStep hk0 M lbl₂)^[fuel] (initialRead hk0) := hrd_f ▸ h1
    rw [if_pos h1, if_pos h2]
    exact congr_arg Option.some (hlbl_f B h1)
  · have h2 : B ∉ (readingStep hk0 M lbl₂)^[fuel] (initialRead hk0) := hrd_f ▸ h1
    rw [if_neg h1, if_neg h2]

/-- **Proposition 7.1 (Number of leaves).** For `d ≥ 2`, `0 < b ≤ 1/16`, `20 ≤ M`, `M + 2 ≤ s`,
    there exist `β₀ > 0` (depending only on `d, b, s`) and `δ_k(β)` (antitone in `β ≥ β₀` with
    `ℓ_k^d δ_k(β) → 0` as `k → ∞`) such that for every `β ≥ β₀`, `k ≥ 2`, and every multiple
    `L ≥ 3 ℓ_k` of `ℓ_k`, `log ∑_λ exp(-β Pay(λ)) ≤ log 2 + δ_k(β) N`. -/
theorem proposition_7_1 (d : ℕ) (hd : 2 ≤ d) (b : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1 / 16)
    (M s : ℕ) (hM : 20 ≤ M) (hs : M + 2 ≤ s) :
    ∃ (β₀ : ℝ) (δ : ℕ → ℝ → ℝ), 0 < β₀ ∧
      (∀ k : ℕ, 2 ≤ k → AntitoneOn (δ k) (Set.Ici β₀)) ∧
      (∀ β : ℝ, β₀ ≤ β →
        Filter.Tendsto (fun k : ℕ => (((levelSide s k) ^ d : ℕ) : ℝ) * δ k β)
          Filter.atTop (nhds 0)) ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ (k : ℕ) (hk : 2 ≤ k) (L : ℕ) [NeZero L]
          [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))],
          levelSide s k ∣ L → 3 * levelSide s k ≤ L →
          have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
          letI := Classical.decEq (Leaf d s k L)
          let allLeaves : Finset (Leaf d s k L) := Finset.univ.image (leafOf hk0 M b)
          Real.log (∑ lam ∈ allLeaves, Real.exp (-β * (payCount hk0 lam : ℝ))) ≤
            Real.log 2 + δ k β * ((L ^ d : ℕ) : ℝ) := by
  have hs0 : 0 < s := by omega
  have hs16 : 16 ≤ s := by omega
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  rcases lemma_5_1 d hd with ⟨c_51, _, hc51, _, h51⟩
  let B_const : ℝ :=
    (1 + Real.log (1 + 3 * c_51 * b) + 2 * (d : ℝ) * Real.log (s : ℝ)) *
      ((3 : ℝ) ^ d / (c_51 * b))
  have hB_pos : 0 < B_const := by
    dsimp [B_const]
    have hlog1 : 0 ≤ Real.log (1 + 3 * c_51 * b) :=
      Real.log_nonneg (by linarith [mul_pos hc51 hb0])
    have hlogs : 0 ≤ Real.log (s : ℝ) := Real.log_nonneg hs1
    positivity
  let C_prime : ℝ := 2 * B_const
  let β₀ : ℝ := 2 * C_prime + 4
  let δ : ℕ → ℝ → ℝ := fun k β =>
    3 * Real.exp (-β / (2 * cBad d b s c_51 (k - 1))) /
      (((levelSide s k) ^ d : ℕ) : ℝ)
  refine ⟨β₀, δ, by positivity, ?_, ?_, ?_⟩
  · -- AntitoneOn (δ k) (Set.Ici β₀)
    intro k _ β₁ _ β₂ _ hβ₁₂
    dsimp only [δ]
    have hcpos : 0 < 2 * cBad d b s c_51 (k - 1) := by
      have := cBad_pos (d := d) hb0 hs0 hc51 (k - 1)
      linarith
    have hdiv_le : -β₂ / (2 * cBad d b s c_51 (k - 1)) ≤
        -β₁ / (2 * cBad d b s c_51 (k - 1)) :=
      div_le_div_of_nonneg_right (by linarith) hcpos.le
    have hexp_le : Real.exp (-β₂ / (2 * cBad d b s c_51 (k - 1))) ≤
        Real.exp (-β₁ / (2 * cBad d b s c_51 (k - 1))) :=
      Real.exp_le_exp.mpr hdiv_le
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · -- Tendsto (fun k => ((levelSide s k)^d : ℝ) * δ k β) atTop (nhds 0)
    intro β hβ
    have hβ_pos : 0 < β := by linarith [show 0 < β₀ by positivity]
    let A : ℝ := (3 : ℝ) ^ d / (c_51 * b)
    have hA_pos : 0 < A := by positivity
    let M_bound : ℝ := (48 * A) / β
    have h_nonneg : ∀ k : ℕ,
        0 ≤ (((levelSide s k) ^ d : ℕ) : ℝ) * δ k β := by
      intro k
      dsimp only [δ]
      positivity
    have h_upper : ∀ k : ℕ,
        (((levelSide s k) ^ d : ℕ) : ℝ) * δ k β ≤ M_bound * ((1 / 8 : ℝ) ^ k) := by
      intro k
      have hls_pos : 0 < (levelSide s k) ^ d := pow_pos (levelSide_pos_p71 hs0 k) d
      have hls_ne : (((levelSide s k) ^ d : ℕ) : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr hls_pos).ne'
      have hmul_eq : (((levelSide s k) ^ d : ℕ) : ℝ) * δ k β =
          3 * Real.exp (-(β / (2 * cBad d b s c_51 (k - 1)))) := by
        dsimp only [δ]
        rw [neg_div]
        field_simp [hls_ne]
      rw [hmul_eq]
      have hpow_k : (1 / 8 : ℝ) ^ (k - 1) ≤ 8 * ((1 / 8 : ℝ) ^ k) := by
        cases k with
        | zero => norm_num
        | succ m =>
            simp only [Nat.add_sub_cancel, pow_succ]
            ring_nf
            exact le_rfl
      have hc_le : cBad d b s c_51 (k - 1) ≤ (8 * A) * ((1 / 8 : ℝ) ^ k) := by
        calc cBad d b s c_51 (k - 1)
            ≤ A * ((1 / 8 : ℝ) ^ (k - 1)) := cBad_le hd hb0 hs16 hc51 (k - 1)
          _ ≤ A * (8 * ((1 / 8 : ℝ) ^ k)) :=
              mul_le_mul_of_nonneg_left hpow_k hA_pos.le
          _ = (8 * A) * ((1 / 8 : ℝ) ^ k) := by ring
      have hc_pos : 0 < cBad d b s c_51 (k - 1) := cBad_pos hb0 hs0 hc51 (k - 1)
      let X := β / (2 * cBad d b s c_51 (k - 1))
      have hX_pos : 0 < X := by positivity
      have hexp_inv : Real.exp (-X) ≤ X⁻¹ := by
        rw [Real.exp_neg]
        have hlt : X ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
        exact inv_anti₀ hX_pos hlt
      calc 3 * Real.exp (-X)
          ≤ 3 * X⁻¹ := mul_le_mul_of_nonneg_left hexp_inv (by norm_num)
        _ = (6 / β) * cBad d b s c_51 (k - 1) := by
            dsimp [X]; field_simp [hβ_pos.ne', hc_pos.ne']; ring
        _ ≤ (6 / β) * ((8 * A) * ((1 / 8 : ℝ) ^ k)) :=
            mul_le_mul_of_nonneg_left hc_le (by positivity)
        _ = M_bound * ((1 / 8 : ℝ) ^ k) := by dsimp [M_bound]; ring
    have h_lim : Filter.Tendsto (fun k : ℕ => M_bound * ((1 / 8 : ℝ) ^ k))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1)).const_mul M_bound
    exact squeeze_zero h_nonneg h_upper h_lim
  · -- Main partition bound
    intro β hβ k hk L hL0 hgrid hdiv hL
    haveI : NeZero L := hL0
    haveI : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1)) := hgrid
    have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
    letI : DecidableEq (Leaf d s k L) := Classical.decEq (Leaf d s k L)
    let allLeaves : Finset (Leaf d s k L) := Finset.univ.image (leafOf hk0 M b)
    show Real.log (∑ lam ∈ allLeaves, Real.exp (-β * (payCount hk0 lam : ℝ))) ≤
      Real.log 2 + δ k β * ((L ^ d : ℕ) : ℝ)
    have hβ_pos : 0 < β := by linarith [show 0 < β₀ by positivity]
    let jTop : Fin k := ⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩
    have hjTop_val : jTop.val = k - 1 := rfl
    have hjTop_succ : jTop.val + 1 = k := by dsimp [jTop]; omega
    let mTop := L / levelSide s (jTop.val + 1)
    letI : NeZero mTop := hgrid jTop
    let leavesEmpty := allLeaves.filter fun lam => badCoords lam jTop = ∅
    let leavesNonempty := allLeaves.filter fun lam => ¬ badCoords lam jTop = ∅
    have hsplit_sum :
        (∑ lam ∈ allLeaves, Real.exp (-β * (payCount hk0 lam : ℝ))) =
          (∑ lam ∈ leavesEmpty, Real.exp (-β * (payCount hk0 lam : ℝ))) +
          (∑ lam ∈ leavesNonempty, Real.exp (-β * (payCount hk0 lam : ℝ))) :=
      (Finset.sum_filter_add_sum_filter_not allLeaves
        (fun lam => badCoords lam jTop = ∅)
        (fun lam => Real.exp (-β * (payCount hk0 lam : ℝ)))).symm
    -- Bound on leavesEmpty (at most 2 leaves, each weight ≤ 1)
    have hsum_empty :
        (∑ lam ∈ leavesEmpty, Real.exp (-β * (payCount hk0 lam : ℝ))) ≤ 2 := by
      have hsub_const : leavesEmpty ⊆ ({constLeaf hk0 .e, constLeaf hk0 .h} : Finset _) := by
        intro lam hlam
        rcases Finset.mem_filter.mp hlam with ⟨hmem_all, hemp⟩
        rcases Finset.mem_image.mp hmem_all with ⟨W, _, rfl⟩
        rcases leaf_mem_constLeaves_of_badTop_empty hk hs0 hdiv hk0 W hemp with he | hh
        · simp [he]
        · simp [hh]
      calc (∑ lam ∈ leavesEmpty, Real.exp (-β * (payCount hk0 lam : ℝ)))
          ≤ ∑ _ ∈ leavesEmpty, (1 : ℝ) := Finset.sum_le_sum fun lam _ => by
              have hnp : -β * (payCount hk0 lam : ℝ) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
              simpa using Real.exp_le_exp.mpr hnp
        _ = (leavesEmpty.card : ℝ) := by simp
        _ ≤ (({constLeaf hk0 .e, constLeaf hk0 .h} : Finset (Leaf d s k L)).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card hsub_const)
        _ ≤ 2 := by
              have hc : ({constLeaf hk0 .e, constLeaf hk0 .h} : Finset (Leaf d s k L)).card ≤ 2 :=
                (Finset.card_insert_le _ _).trans (by simp)
              exact_mod_cast hc
    -- Bound on leavesNonempty
    let validTopCodes : Finset (Torus d mTop → Option BlockLabel) :=
      Finset.univ.filter fun tc => (Finset.univ.filter (fun c => tc c ≠ none)).Nonempty
    let maxPay : ℕ := leavesNonempty.sup (payCount hk0)
    have h51_all : ∀ W : Finset (Torus d L),
        let lam := leafOf hk0 M b W
        (∀ B ∈ lam.read, lam.label B = some .n →
          c_51 * levelGap b (B.1.val + 1) *
              (((levelSide s (B.1.val + 1) / s : ℕ) : ℝ) ^ (d - 1)) ≤
            (payCountIn hk0 lam (blockSites B) : ℝ)) ∧
        (∀ (j : Fin k) (c₁ c₂ : Torus d (L / levelSide s (j.val + 1))),
          gridNeighbor c₁ c₂ →
          (⟨j, c₁⟩ : GridBlock d s k L) ∈ lam.read →
          (⟨j, c₂⟩ : GridBlock d s k L) ∈ lam.read →
          lam.label ⟨j, c₁⟩ = some .e →
          lam.label ⟨j, c₂⟩ = some .h →
          ∀ (corner : Torus d (L / levelSide s (j.val + 1))),
            let cube2d : Finset (Torus d (L / levelSide s (j.val + 1))) :=
              (Finset.univ : Finset (Fin d → Fin 2)).image fun δ i =>
                corner i + ((δ i).val : ZMod (L / levelSide s (j.val + 1)))
            c₁ ∈ cube2d → c₂ ∈ cube2d →
            let B0 : Finset (Torus d L) := cube2d.biUnion fun c' => blockSites ⟨j, c'⟩
            c_51 * (((levelSide s (j.val + 1) / s : ℕ) : ℝ) ^ (d - 1)) ≤
              (payCountIn hk0 lam B0 : ℝ)) ∧
        (∀ B' : GridBlock d s k L,
          0 < B'.1.val → (∀ C ∈ blockChildren B', C ∈ lam.read) →
          1 ≤ payCountIn hk0 lam (blockNeighborhood B')) := by
      intro W
      rcases h51 b hb0 hb1 M s k L hk hM hs hdiv hL W with ⟨h1, h2, h3, _⟩
      exact ⟨h1, h2, h3⟩
    have htop_supp_eq : ∀ W : Finset (Torus d L),
        Finset.univ.filter (fun c => topCode hk0 (leafOf (s := s) hk0 M b W) c ≠ none) =
          badCoords (leafOf (s := s) hk0 M b W) jTop := by
      intro W
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hrd : (⟨jTop, c⟩ : GridBlock d s k L) ∈ (leafOf (s := s) hk0 M b W).read := by
        have h0 : (⟨jTop, c⟩ : GridBlock d s k L) ∈ initialRead hk0 := by
          simp [initialRead, jTop]
        exact iterate_readingStep_mono hk0 M (blockLabelOf b W) (initialRead hk0)
          (Nat.zero_le _) h0
      have hlbl : (leafOf (s := s) hk0 M b W).label ⟨jTop, c⟩ = some (blockLabelOf b W ⟨jTop, c⟩) := by
        change (⟨jTop, c⟩ : GridBlock d s k L) ∈ runReading hk0 M (blockLabelOf b W) at hrd
        simp [leafOf, hrd]
      unfold topCode
      by_cases hc : c ∈ badCoords (leafOf (s := s) hk0 M b W) jTop
      · dsimp only [jTop] at hc hlbl ⊢
        simp [hc, hlbl]
      · dsimp only [jTop] at hc ⊢
        simp [hc]
    have hmaps_top : ∀ lam ∈ leavesNonempty, topCode hk0 lam ∈ validTopCodes := by
      intro lam hlam
      rcases Finset.mem_filter.mp hlam with ⟨hmem_all, hne⟩
      rcases Finset.mem_image.mp hmem_all with ⟨W, _, rfl⟩
      simp only [validTopCodes, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [htop_supp_eq W]
      exact Finset.nonempty_iff_ne_empty.mpr hne
    have hmaps_pay : ∀ lam ∈ leavesNonempty, payCount hk0 lam ∈ Finset.Icc 1 maxPay := by
      intro lam hlam
      rcases Finset.mem_filter.mp hlam with ⟨hmem_all, hne⟩
      have hne' : (badCoords lam jTop).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      rcases Finset.mem_image.mp hmem_all with ⟨W, _, hW⟩
      have hcard_pos : (1 : ℝ) ≤ ((badCoords lam jTop).card : ℝ) := by
        exact_mod_cast hne'.card_pos
      have hbad_le : ((badCoords lam jTop).card : ℝ) ≤
          cBad d b s c_51 (k - 1) * (payCount hk0 lam : ℝ) := by
        rw [← hW]
        rcases h51_all W with ⟨h1, h2, _⟩
        exact card_badCoords_le hk hb0 hb1 hM hs hc51 hdiv hk0 W h1 h2 jTop
      have hc_pos : 0 < cBad d b s c_51 (k - 1) := cBad_pos hb0 hs0 hc51 (k - 1)
      have hpay_pos : 1 ≤ payCount hk0 lam := by
        by_contra h0
        have hz : payCount hk0 lam = 0 := by omega
        rw [hz, Nat.cast_zero, mul_zero] at hbad_le
        linarith
      exact Finset.mem_Icc.mpr ⟨hpay_pos, Finset.le_sup (f := payCount hk0) hlam⟩
    have hsum_aTerm_le : (∑ j : Fin (k - 1), aTerm d b s c_51 j.val) ≤ C_prime := by
      rw [Fin.sum_univ_eq_sum_range]
      calc (∑ j ∈ Finset.range (k - 1), aTerm d b s c_51 j)
          ≤ ∑ j ∈ Finset.range (k - 1), B_const * ((1 / 4 : ℝ) ^ j) :=
            Finset.sum_le_sum fun j _ => aTerm_le hd hb0 hs16 hc51 j
        _ = B_const * ∑ j ∈ Finset.range (k - 1), (1 / 4 : ℝ) ^ j := by
            rw [← Finset.mul_sum]
        _ ≤ B_const * 2 :=
            mul_le_mul_of_nonneg_left (sum_quarter_pow_le (k - 1)) hB_pos.le
        _ = C_prime := by dsimp [C_prime]; ring
    have hfiber_card : ∀ (tc : Torus d mTop → Option BlockLabel), tc ∈ validTopCodes →
        ∀ n ∈ Finset.Icc 1 maxPay,
          (((leavesNonempty.filter (fun lam => topCode hk0 lam = tc)).filter
              (fun lam => payCount hk0 lam = n)).card : ℝ) ≤
            Real.exp (C_prime * (n : ℝ)) := by
      intro tc _ n _
      let fib := (leavesNonempty.filter (fun lam => topCode hk0 lam = tc)).filter
        (fun lam => payCount hk0 lam = n)
      let validSub (j : Fin (k - 1)) :
          Finset (Idx d s (prevLevel (succLevel j)).val n → Option BlockLabel) :=
        Finset.univ.filter fun f =>
          (Finset.univ.filter (fun p => f p ≠ none)).card ≤
            ⌊cBad d b s c_51 (prevLevel (succLevel j)).val * (n : ℝ)⌋₊
      let box := Fintype.piFinset validSub
      have hmaps_sub : Set.MapsTo (fun lam => subCode hk0 M lam n)
          (fib : Set (Leaf d s k L)) (box : Set _) := by
        intro lam hlam
        simp only [Finset.mem_coe, fib, leavesNonempty, Finset.mem_filter] at hlam
        rcases hlam with ⟨⟨⟨hmem_all, _⟩, _⟩, hpay_n⟩
        rcases Finset.mem_image.mp hmem_all with ⟨W, _, rfl⟩
        rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro j
        simp only [validSub, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hpay_n]
        rcases h51_all W with ⟨h1, h2, _⟩
        exact card_subCode_support_le hk hb0 hb1 hM hs hc51 hdiv hk0 W ⟨h1, h2⟩ j
      have hinj_sub : (fib : Set (Leaf d s k L)).InjOn (fun lam => subCode hk0 M lam n) := by
        intro lam₁ h₁ lam₂ h₂ hsc
        simp only [Finset.mem_coe, fib, leavesNonempty, Finset.mem_filter] at h₁ h₂
        rcases h₁ with ⟨⟨⟨hall₁, hne₁⟩, htc₁⟩, hn₁⟩
        rcases h₂ with ⟨⟨⟨hall₂, _⟩, htc₂⟩, hn₂⟩
        rcases Finset.mem_image.mp hall₁ with ⟨W₁, _, rfl⟩
        rcases Finset.mem_image.mp hall₂ with ⟨W₂, _, rfl⟩
        exact subCode_injOn_leaves hk hb0 hb1 hs0 hdiv hk0 W₁ W₂
          (h51_all W₁).2.2 (h51_all W₂).2.2
          (Finset.nonempty_iff_ne_empty.mpr hne₁)
          hn₁ hn₂ (htc₁.trans htc₂.symm) hsc
      have hcard_box : fib.card ≤ box.card :=
        Finset.card_le_card_of_injOn _ hmaps_sub hinj_sub
      calc (fib.card : ℝ)
          ≤ (box.card : ℝ) := Nat.cast_le.mpr hcard_box
        _ = ∏ j : Fin (k - 1), ((validSub j).card : ℝ) := by
            rw [Fintype.card_piFinset, Nat.cast_prod]
        _ ≤ ∏ j : Fin (k - 1), Real.exp (aTerm d b s c_51 j.val * (n : ℝ)) := by
            refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j _ => ?_
            have hj_eq : (prevLevel (succLevel j)).val = j.val := rfl
            have hidx_card : Fintype.card (Idx d s (prevLevel (succLevel j)).val n) =
                mSize d s (prevLevel (succLevel j)).val * n := by
              simp only [Idx, mSize, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
              ring
            have hbd := subCode_card_exp_le_aTerm (d := d) hb0 hs0 hc51
              (prevLevel (succLevel j)).val n hidx_card
            dsimp only [validSub]
            rwa [hj_eq] at hbd
        _ = Real.exp ((∑ j : Fin (k - 1), aTerm d b s c_51 j.val) * (n : ℝ)) := by
            rw [← Real.exp_sum, Finset.sum_mul]
        _ ≤ Real.exp (C_prime * (n : ℝ)) :=
            Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_right hsum_aTerm_le (Nat.cast_nonneg n))
    let r_top : ℝ := Real.exp (-β / (2 * cBad d b s c_51 (k - 1)))
    have hweight_split : ∀ lam ∈ leavesNonempty,
        ∀ (tc : Torus d mTop → Option BlockLabel) (n : ℕ),
          topCode hk0 lam = tc → payCount hk0 lam = n →
          Real.exp (-β * (payCount hk0 lam : ℝ)) ≤
            (r_top ^ (Finset.univ.filter (fun c => tc c ≠ none)).card) *
              Real.exp (-(β / 2) * (n : ℝ)) := by
      intro lam hlam tc n htc hn
      rcases Finset.mem_filter.mp hlam with ⟨hall, _⟩
      rcases Finset.mem_image.mp hall with ⟨W, _, hW⟩
      have hsupp_card : ((Finset.univ.filter (fun c => tc c ≠ none)).card : ℝ) ≤
          cBad d b s c_51 (k - 1) * (n : ℝ) := by
        rw [← htc, ← hW, htop_supp_eq W, ← hn, ← hW]
        rcases h51_all W with ⟨h1, h2, _⟩
        exact card_badCoords_le hk hb0 hb1 hM hs hc51 hdiv hk0 W h1 h2 jTop
      have hc_pos : 0 < cBad d b s c_51 (k - 1) := cBad_pos hb0 hs0 hc51 (k - 1)
      have hhalf : -(β / 2) * (n : ℝ) ≤
          ((Finset.univ.filter (fun c => tc c ≠ none)).card : ℝ) *
            (-β / (2 * cBad d b s c_51 (k - 1))) := by
        have hdiv : ((Finset.univ.filter (fun c => tc c ≠ none)).card : ℝ) /
            cBad d b s c_51 (k - 1) ≤ (n : ℝ) :=
          (div_le_iff₀ hc_pos).mpr (by linarith [hsupp_card])
        have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ β / 2)
        have hrew : (β / 2) * (((Finset.univ.filter (fun c => tc c ≠ none)).card : ℝ) /
            cBad d b s c_51 (k - 1)) =
            -(((Finset.univ.filter (fun c => tc c ≠ none)).card : ℝ) *
              (-β / (2 * cBad d b s c_51 (k - 1)))) := by
          field_simp [hc_pos.ne']
        linarith
      rw [hn]
      calc Real.exp (-β * (n : ℝ))
          = Real.exp (-(β / 2) * (n : ℝ) + (-(β / 2) * (n : ℝ))) := by
              congr 1; ring
        _ ≤ Real.exp (((Finset.univ.filter (fun c => tc c ≠ none)).card : ℝ) *
              (-β / (2 * cBad d b s c_51 (k - 1))) + (-(β / 2) * (n : ℝ))) :=
              Real.exp_le_exp.mpr (by linarith)
        _ = (r_top ^ (Finset.univ.filter (fun c => tc c ≠ none)).card) *
              Real.exp (-(β / 2) * (n : ℝ)) := by
              rw [Real.exp_add, Real.exp_nat_mul]
    have hsum_nonempty :
        (∑ lam ∈ leavesNonempty, Real.exp (-β * (payCount hk0 lam : ℝ))) ≤
          Real.exp ((3 * r_top) * (Fintype.card (Torus d mTop) : ℝ)) - 1 := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_top]
      have hinner : ∀ tc ∈ validTopCodes,
          (∑ lam ∈ leavesNonempty.filter (fun lam => topCode hk0 lam = tc),
            Real.exp (-β * (payCount hk0 lam : ℝ))) ≤
          (r_top ^ (Finset.univ.filter (fun c => tc c ≠ none)).card) *
            (∑ n ∈ Finset.Icc 1 maxPay, Real.exp ((C_prime - β / 2) * (n : ℝ))) := by
        intro tc htc
        have hmaps_pay_tc : ∀ lam ∈ leavesNonempty.filter (fun lam => topCode hk0 lam = tc),
            payCount hk0 lam ∈ Finset.Icc 1 maxPay :=
          fun lam hl => hmaps_pay lam (Finset.mem_of_mem_filter _ hl)
        rw [← Finset.sum_fiberwise_of_maps_to hmaps_pay_tc]
        calc (∑ n ∈ Finset.Icc 1 maxPay,
              ∑ lam ∈ (leavesNonempty.filter (fun lam => topCode hk0 lam = tc)).filter
                (fun lam => payCount hk0 lam = n),
                Real.exp (-β * (payCount hk0 lam : ℝ)))
            ≤ ∑ n ∈ Finset.Icc 1 maxPay,
              ∑ _ ∈ (leavesNonempty.filter (fun lam => topCode hk0 lam = tc)).filter
                (fun lam => payCount hk0 lam = n),
                ((r_top ^ (Finset.univ.filter (fun c => tc c ≠ none)).card) *
                  Real.exp (-(β / 2) * (n : ℝ))) := by
                refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun lam hlam => ?_
                rcases Finset.mem_filter.mp hlam with ⟨hl1, hln⟩
                rcases Finset.mem_filter.mp hl1 with ⟨hl0, hltc⟩
                exact hweight_split lam hl0 tc n hltc hln
          _ = ∑ n ∈ Finset.Icc 1 maxPay,
              (((leavesNonempty.filter (fun lam => topCode hk0 lam = tc)).filter
                (fun lam => payCount hk0 lam = n)).card : ℝ) *
              ((r_top ^ (Finset.univ.filter (fun c => tc c ≠ none)).card) *
                Real.exp (-(β / 2) * (n : ℝ))) := by
                refine Finset.sum_congr rfl fun n _ => ?_
                simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ n ∈ Finset.Icc 1 maxPay,
              Real.exp (C_prime * (n : ℝ)) *
              ((r_top ^ (Finset.univ.filter (fun c => tc c ≠ none)).card) *
                Real.exp (-(β / 2) * (n : ℝ))) := by
                refine Finset.sum_le_sum fun n hn => ?_
                exact mul_le_mul_of_nonneg_right (hfiber_card tc htc n hn) (by positivity)
          _ = (r_top ^ (Finset.univ.filter (fun c => tc c ≠ none)).card) *
              ∑ n ∈ Finset.Icc 1 maxPay, Real.exp ((C_prime - β / 2) * (n : ℝ)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun n _ => ?_
                have hexp_mul : Real.exp (C_prime * (n : ℝ)) * Real.exp (-(β / 2) * (n : ℝ)) =
                    Real.exp ((C_prime - β / 2) * (n : ℝ)) := by
                  rw [← Real.exp_add]; congr 1; ring
                calc Real.exp (C_prime * (n : ℝ)) *
                      (r_top ^ (Finset.univ.filter (fun c => tc c ≠ none)).card *
                        Real.exp (-(β / 2) * (n : ℝ)))
                    = r_top ^ (Finset.univ.filter (fun c => tc c ≠ none)).card *
                      (Real.exp (C_prime * (n : ℝ)) * Real.exp (-(β / 2) * (n : ℝ))) := by ring
                  _ = r_top ^ (Finset.univ.filter (fun c => tc c ≠ none)).card *
                      Real.exp ((C_prime - β / 2) * (n : ℝ)) := by rw [hexp_mul]
      have htail_le_one :
          (∑ n ∈ Finset.Icc 1 maxPay, Real.exp ((C_prime - β / 2) * (n : ℝ))) ≤ 1 := by
        have hdiff : C_prime - β / 2 ≤ -1 := by
          dsimp [β₀] at hβ; linarith
        calc (∑ n ∈ Finset.Icc 1 maxPay, Real.exp ((C_prime - β / 2) * (n : ℝ)))
            ≤ ∑ n ∈ Finset.Icc 1 maxPay, (1 / 2 : ℝ) ^ n := by
                refine Finset.sum_le_sum fun n _ => ?_
                have h1 : Real.exp ((C_prime - β / 2) * (n : ℝ)) ≤
                    Real.exp ((n : ℝ) * (-1)) := by
                  apply Real.exp_le_exp.mpr
                  nlinarith [Nat.cast_nonneg (α := ℝ) n]
                rw [Real.exp_nat_mul] at h1
                exact h1.trans (pow_le_pow_left₀ (Real.exp_nonneg _) exp_neg_one_le_half n)
          _ ≤ 1 := sum_half_pow_Icc_le maxPay
      have htail_nn :
          0 ≤ ∑ n ∈ Finset.Icc 1 maxPay, Real.exp ((C_prime - β / 2) * (n : ℝ)) :=
        Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
      have htop_sum_eq :
          (∑ tc ∈ validTopCodes, r_top ^ (Finset.univ.filter (fun c => tc c ≠ none)).card) =
            (1 + 3 * r_top) ^ Fintype.card (Torus d mTop) - 1 :=
        sum_nonempty_option_codes r_top
      have htop_sum_nn :
          0 ≤ ∑ tc ∈ validTopCodes, r_top ^ (Finset.univ.filter (fun c => tc c ≠ none)).card :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hpow_exp : (1 + 3 * r_top) ^ Fintype.card (Torus d mTop) ≤
          Real.exp ((3 * r_top) * (Fintype.card (Torus d mTop) : ℝ)) := by
        calc (1 + 3 * r_top) ^ Fintype.card (Torus d mTop)
            ≤ (Real.exp (3 * r_top)) ^ Fintype.card (Torus d mTop) :=
              pow_le_pow_left₀ (by positivity)
                (by linarith [Real.add_one_le_exp (3 * r_top)]) _
          _ = Real.exp ((3 * r_top) * (Fintype.card (Torus d mTop) : ℝ)) := by
              rw [← Real.exp_nat_mul, mul_comm]
      calc (∑ tc ∈ validTopCodes,
            ∑ lam ∈ leavesNonempty.filter (fun lam => topCode hk0 lam = tc),
              Real.exp (-β * (payCount hk0 lam : ℝ)))
          ≤ ∑ tc ∈ validTopCodes,
              (r_top ^ (Finset.univ.filter (fun c => tc c ≠ none)).card) *
                (∑ n ∈ Finset.Icc 1 maxPay, Real.exp ((C_prime - β / 2) * (n : ℝ))) :=
            Finset.sum_le_sum hinner
        _ = (∑ tc ∈ validTopCodes,
              r_top ^ (Finset.univ.filter (fun c => tc c ≠ none)).card) *
              (∑ n ∈ Finset.Icc 1 maxPay, Real.exp ((C_prime - β / 2) * (n : ℝ))) := by
            rw [← Finset.sum_mul]
        _ ≤ (∑ tc ∈ validTopCodes,
              r_top ^ (Finset.univ.filter (fun c => tc c ≠ none)).card) * 1 :=
            mul_le_mul_of_nonneg_left htail_le_one htop_sum_nn
        _ = (1 + 3 * r_top) ^ Fintype.card (Torus d mTop) - 1 := by
            rw [mul_one, htop_sum_eq]
        _ ≤ Real.exp ((3 * r_top) * (Fintype.card (Torus d mTop) : ℝ)) - 1 := by
            linarith
    -- Combine leavesEmpty and leavesNonempty and take Real.log
    let X_top := (3 * r_top) * (Fintype.card (Torus d mTop) : ℝ)
    have hX_top_nn : 0 ≤ X_top := by positivity
    have hexp_ge_one : 1 ≤ Real.exp X_top := by
      simpa using Real.exp_le_exp.mpr hX_top_nn
    have htot_le :
        (∑ lam ∈ allLeaves, Real.exp (-β * (payCount hk0 lam : ℝ))) ≤
          2 * Real.exp X_top := by
      rw [hsplit_sum]
      linarith [hsum_empty, hsum_nonempty, hexp_ge_one]
    have hall_ne : allLeaves.Nonempty :=
      ⟨leafOf hk0 M b ∅, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have htot_pos :
        0 < ∑ lam ∈ allLeaves, Real.exp (-β * (payCount hk0 lam : ℝ)) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) hall_ne
    have hcard_mTop : (Fintype.card (Torus d mTop) : ℝ) =
        ((L ^ d : ℕ) : ℝ) / (((levelSide s k) ^ d : ℕ) : ℝ) := by
      have hc1 : Fintype.card (Torus d mTop) = mTop ^ d := by
        simp [Torus, ZMod.card]
      have hmTop_eq : mTop * levelSide s k = L := by
        dsimp [mTop]
        rw [hjTop_succ]
        exact Nat.div_mul_cancel hdiv
      have hpow_L : mTop ^ d * (levelSide s k) ^ d = L ^ d := by
        rw [← mul_pow, hmTop_eq]
      have hls_pos : 0 < (levelSide s k) ^ d := pow_pos (levelSide_pos_p71 hs0 k) d
      have hls_ne : (((levelSide s k) ^ d : ℕ) : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr hls_pos).ne'
      rw [hc1, eq_div_iff hls_ne]
      exact_mod_cast hpow_L
    have hX_eq : X_top = δ k β * ((L ^ d : ℕ) : ℝ) := by
      dsimp [X_top, δ, r_top]
      rw [hcard_mTop]
      ring
    calc Real.log (∑ lam ∈ allLeaves, Real.exp (-β * (payCount hk0 lam : ℝ)))
        ≤ Real.log (2 * Real.exp X_top) := Real.log_le_log htot_pos htot_le
      _ = Real.log 2 + Real.log (Real.exp X_top) :=
          Real.log_mul (by norm_num) (Real.exp_ne_zero _)
      _ = Real.log 2 + X_top := by rw [Real.log_exp]
      _ = Real.log 2 + δ k β * ((L ^ d : ℕ) : ℝ) := by rw [hX_eq]


-- END PROP 7.1

/-- Reading-algorithm termination invariants needed in Proposition 6.1 and Theorem 1.3(a):
    every cube within distance `M` of the contour has been read, and every deep block has
    density `≤ 2b` (if `e`) or `≥ 1 - 2b` (if `h`). -/
theorem leaf_termination_invariants {d s k L : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (M : ℕ) (hM : 20 ≤ M) (hs : M + 2 ≤ s)
    (hdiv : levelSide s k ∣ L) (hL : 3 * levelSide s k ≤ L)
    (b : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1 / 16) (W : Finset (Torus d L)) :
    have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
    let lam := leafOf hk0 M b W
    letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
    (∀ q : Torus d (L / levelSide s 1),
      contourDist (leafCubeKind hk0 lam) q ≤ (M : WithTop ℕ) →
      (⟨⟨0, hk0⟩, q⟩ : GridBlock d s k L) ∈ lam.read) ∧
    (∀ B : GridBlock d s k L,
      isDeepBlock lam.read (fun B' => (lam.label B').getD .n) B →
      ((lam.label B = some .e ∧
          ((W ∩ blockSites B).card : ℝ) ≤ 2 * b * ((blockSites B).card : ℝ)) ∨
        (lam.label B = some .h ∧
          ((blockSites B \ W).card : ℝ) ≤ 2 * b * ((blockSites B).card : ℝ)))) ∧
    (∀ c : Torus d (L / levelSide s (k - 1 + 1)),
      let B : GridBlock d s k L := ⟨⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩, c⟩
      B ∈ lam.read ∧
      (¬ isDeepBlock lam.read (fun B' => (lam.label B').getD .n) B →
        ∀ C ∈ blockChildren B, C ∈ lam.read)) := by
  have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
  letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk0⟩
  have hs_pos : 0 < s := by omega
  set lam : Leaf d s k L := leafOf (s := s) hk0 M b W
  set lbl : GridBlock d s k L → BlockLabel := blockLabelOf b W
  set rd : Finset (GridBlock d s k L) := runReading (s := s) hk0 M lbl
  refine ⟨?_, ?_, ?_⟩
  · intro q hdist
    by_contra hnot
    rw [leafCubeKind_eq (s := s)] at hdist
    set Cset := contourCubes (cubeKindOf hk0 rd lbl)
    by_cases hC : Cset.Nonempty
    · unfold contourDist at hdist
      dsimp only at hdist
      rw [dif_pos hC] at hdist
      have hmin_le : (Cset.image (fun q' => torusLinfDist q q')).min' (hC.image _) ≤ M := by
        exact_mod_cast hdist
      have hmin_mem : (Cset.image (fun q' => torusLinfDist q q')).min' (hC.image _) ∈
          Cset.image (fun q' => torusLinfDist q q') := Finset.min'_mem _ _
      rcases Finset.mem_image.mp hmin_mem with ⟨q', hq'C, hq'eq⟩
      rw [← hq'eq] at hmin_le
      rcases exists_deep_ancestor_of_not_read hs_pos hdiv hk0 M lbl q hnot with ⟨B, hdeep, hsub⟩
      exact runReading_no_r3 hs_pos hdiv hk0 M lbl hdeep q hsub q' hq'C hmin_le
    · unfold contourDist at hdist
      dsimp only at hdist
      rw [dif_neg hC, top_le_iff] at hdist
      exact absurd hdist (by simp)
  · intro B hdeep_lam
    have hdeep : isDeepBlock rd lbl B := (leaf_isDeepBlock_iff (s := s) hk0 M b W B).mp hdeep_lam
    have hB_in : B ∈ rd := hdeep.2.1
    have hlam_lbl : lam.label B = some (lbl B) := by
      dsimp [lam, leafOf]
      rw [if_pos hB_in]
    have hℓ_pos : 0 < levelSide s (B.1.val + 1) := levelSide_pos hs_pos _
    have hℓ_dvd : levelSide s (B.1.val + 1) ∣ L :=
      dvd_trans (levelSide_dvd_of_le s (by omega) B.1.isLt) hdiv
    have hcard_pos : (0 : ℝ) < ((blockSites B).card : ℝ) := by
      unfold blockSites
      rw [cubeSites_card hℓ_pos hℓ_dvd B.2]
      exact_mod_cast Nat.pow_pos hℓ_pos
    obtain ⟨hbj_pos, hbj_le, hbj_lt⟩ := levelThresh_bounds hb0 hb1 (by omega : 1 ≤ B.1.val + 1)
    rcases hdeep.2.2.1 with he | hh
    · left
      refine ⟨by rw [hlam_lbl, he], ?_⟩
      have hu_le : ((W ∩ blockSites B).card : ℝ) / ((blockSites B).card : ℝ) ≤
          levelThresh b (B.1.val + 1) := by
        by_contra hnot
        push_neg at hnot
        dsimp [lbl, blockLabelOf] at he
        rw [if_neg (not_le.mpr hnot)] at he
        split_ifs at he
      have hmul : ((W ∩ blockSites B).card : ℝ) ≤
          levelThresh b (B.1.val + 1) * ((blockSites B).card : ℝ) :=
        (div_le_iff₀ hcard_pos).mp hu_le
      nlinarith
    · right
      refine ⟨by rw [hlam_lbl, hh], ?_⟩
      have hu_ge : 1 - levelThresh b (B.1.val + 1) ≤
          ((W ∩ blockSites B).card : ℝ) / ((blockSites B).card : ℝ) := by
        dsimp [lbl, blockLabelOf] at hh
        split_ifs at hh with h1 h2
        exact h2
      have hmul : (1 - levelThresh b (B.1.val + 1)) * ((blockSites B).card : ℝ) ≤
          ((W ∩ blockSites B).card : ℝ) :=
        (le_div_iff₀ hcard_pos).mp hu_ge
      have hpart : (blockSites B \ W).card + (W ∩ blockSites B).card = (blockSites B).card := by
        rw [Finset.inter_comm]
        exact Finset.card_sdiff_add_card_inter (blockSites B) W
      have hpartR : ((blockSites B \ W).card : ℝ) + ((W ∩ blockSites B).card : ℝ) =
          ((blockSites B).card : ℝ) := by
        exact_mod_cast hpart
      nlinarith
  · intro c
    let B : GridBlock d s k L := ⟨⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩, c⟩
    have hB_in : B ∈ rd := by
      apply initialRead_subset_runReading hk0 M lbl
      simp [initialRead, B]
    refine ⟨hB_in, fun hndeep_lam => ?_⟩
    have hndeep : ¬ isDeepBlock rd lbl B :=
      fun h => hndeep_lam ((leaf_isDeepBlock_iff (s := s) hk0 M b W B).mpr h)
    have hB_pos : 0 < B.1.val := by dsimp [B]; omega
    exact runReading_no_r2 hk0 M lbl hB_in hB_pos hndeep
end FalicovKimball