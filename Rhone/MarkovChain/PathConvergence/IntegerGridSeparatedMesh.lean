/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.PathConvergence.IntegerGridPath
public import Rhone.Probability.Skorokhod.SeparatedMeshCompactness

/-! # Removing repeated marks from a generation-grid path -/

@[expose] public section

namespace Rhone.MarkovChain

open Finset External.RandomTrees.Skorokhod

noncomputable def gridChangeIndices {S : Type*} (w : ℕ → S) (k : ℕ) : Finset ℕ := by
  classical
  exact (range k).filter (fun i => w i ≠ w (i + 1))

@[simp] theorem mem_gridChangeIndices {S : Type*} {w : ℕ → S} {k i : ℕ} :
    i ∈ gridChangeIndices w k ↔ i < k ∧ w i ≠ w (i + 1) := by
  classical
  simp [gridChangeIndices]

theorem gridChangeIndices_card_le_of_monotone {S : Type*} [PartialOrder S] [Fintype S]
    {w : ℕ → S} (hw : Monotone w) (k : ℕ) :
    (gridChangeIndices w k).card ≤ Fintype.card S := by
  let g (i : gridChangeIndices w k) := w i.val
  have hlt (i j : gridChangeIndices w k) (hij : i.val < j.val) : g i < g j := by
    have hi := (mem_gridChangeIndices.mp i.property).2
    exact (lt_of_le_of_ne (hw (Nat.le_succ i.val)) hi).trans_le (hw hij)
  have hg : Function.Injective g := by
    intro i j h
    apply Subtype.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact (hlt i j hij).ne h
    · exact (hlt j i hji).ne h.symm
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg

private theorem eq_of_no_grid_changes {S : Type*} (w : ℕ → S) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ j, a ≤ j → j < b → w j = w (j + 1)) : w a = w b := by
  have aux (n : ℕ) (han : a ≤ n) : n ≤ b → w a = w n := by
    induction n, han using Nat.le_induction with
    | base => intro _; rfl
    | succ n han ih =>
      intro hn
      exact (ih (Nat.le_of_succ_le hn)).trans (h n han (Nat.lt_of_succ_le hn))
  exact aux b hab le_rfl

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem integerGridPath_has_separated_timeMesh {T c δ : ℝ} {S : Type*} [MetricSpace S]
    (hc : 0 < c) (hT : 0 < T) (hδ : 0 < δ) (hδT : δ ≤ T) (w : ℕ → S) (K : ℕ)
    (hK : (gridChangeIndices w ⌊T / c⌋₊).card ≤ K)
    (hborder : ∀ i ∈ gridChangeIndices w ⌊T / c⌋₊,
      δ ≤ ((i + 1 : ℕ) : ℝ) * c ∧ ((i + 1 : ℕ) : ℝ) * c + δ ≤ T)
    (hgap : ∀ i ∈ gridChangeIndices w ⌊T / c⌋₊, ∀ j ∈ gridChangeIndices w ⌊T / c⌋₊,
      i < j → ((i + 1 : ℕ) : ℝ) * c + δ ≤ ((j + 1 : ℕ) : ℝ) * c) :
    ∃ n ≤ K, ∃ a : StrictTimeMesh n T, ∃ z : Fin (n + 2) → S,
      (∀ i j, i < j → (a.val i : ℝ) + δ ≤ (a.val j : ℝ)) ∧
        integerGridPath c hT w = timeMeshPath a z := by
  classical
  let k := ⌊T / c⌋₊
  let J := gridChangeIndices w k
  let m := J.card
  let e : Fin m ↪o ℕ := J.orderEmbOfFin rfl
  have he (i : Fin m) : e i ∈ J := J.orderEmbOfFin_mem rfl i
  have he_surj {i : ℕ} (hi : i ∈ J) : ∃ j : Fin m, e j = i := by
    change i ∈ Set.range e
    rw [Finset.range_orderEmbOfFin]
    exact hi
  let s (i : Fin m) := ((e i + 1 : ℕ) : ℝ) * c
  have hs : StrictMono s := fun i j hij =>
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.succ_lt_succ (e.strictMono hij))) hc
  have hsv (i : Fin m) : 0 < s i ∧ s i < T :=
    ⟨hδ.trans_le (hborder (e i) (he i)).1,
      (lt_add_of_pos_right (s i) hδ).trans_le (hborder (e i) (he i)).2⟩
  let a := arrivalTimeMesh s hT hs hsv
  let v : Fin (m + 1) → S := Fin.cases (w 0) (fun i => w (e i + 1))
  let z : Fin (m + 2) → S := Fin.lastCases (w k) v
  have ha0 : (a.val 0 : ℝ) = 0 := a.property.2.1
  have haT : (a.val (Fin.last (m + 1)) : ℝ) = T := a.property.2.2
  have has (i : Fin m) : (a.val i.castSucc.succ : ℝ) = s i := by
    simp [a, arrivalTimeMesh, horizonTimes]
  have hsep (i j : Fin (m + 2)) (hij : i < j) :
      (a.val i : ℝ) + δ ≤ (a.val j : ℝ) := by
    induction j using Fin.lastCases with
    | last =>
      rw [haT]
      induction i using Fin.lastCases with
      | last => exact (lt_irrefl _ hij).elim
      | cast i =>
        induction i using Fin.cases with
        | zero =>
          change (a.val 0 : ℝ) + δ ≤ T
          rw [ha0, zero_add]
          exact hδT
        | succ i =>
          rw [Fin.castSucc_succ, has]
          exact (hborder _ (he i)).2
    | cast j =>
      induction j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ j =>
        rw [Fin.castSucc_succ, has]
        induction i using Fin.lastCases with
        | last => exact ((not_lt_of_ge (Fin.le_last _)) hij).elim
        | cast i =>
          induction i using Fin.cases with
          | zero =>
            change (a.val 0 : ℝ) + δ ≤ s j
            rw [ha0, zero_add]
            exact (hborder _ (he j)).1
          | succ i =>
            rw [Fin.castSucc_succ, has]
            have h' : i < j := by
              change i.val + 1 < j.val + 1 at hij
              exact Nat.lt_of_succ_lt_succ hij
            exact hgap _ (he i) _ (he j) (e.strictMono h')
  refine ⟨m, hK, a, z, hsep, ?_⟩
  apply External.RandomTrees.Skorokhod.ext
  intro t
  rw [integerGridPath_apply hc hT]
  change w ⌊(t : ℝ) / c⌋₊ = timeMeshStep a.val a.property.2.1 z t
  by_cases ht : (t : ℝ) = T
  · have hle : a.val (Fin.last (m + 1)) ≤ t := by change _ ≤ (t : ℝ); rw [haT, ht]
    have hafter (j : Fin (m + 2)) (hj : Fin.last (m + 1) < j) : t < a.val j :=
      ((not_lt_of_ge (Fin.le_last j)) hj).elim
    rw [timeMeshStep_eq_of_rank _ _ _ _ _ hle hafter]
    simp [z, k, ht]
  · have htlt : (t : ℝ) < T := lt_of_le_of_ne t.property.2 ht
    let r := ⌊(t : ℝ) / c⌋₊
    have hr : r ≤ k := Nat.floor_mono (div_le_div_of_nonneg_right t.property.2 hc.le)
    obtain ⟨n, hn, hprefix⟩ := exists_arrival_prefix (T := r) e.monotone
    let p : Fin (m + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
    have htick (i : Fin m) : s i ≤ (t : ℝ) ↔ e i < r := by
      change ((e i + 1 : ℕ) : ℝ) * c ≤ (t : ℝ) ↔ e i < r
      rw [← le_div_iff₀ hc, ← Nat.le_floor_iff (div_nonneg t.property.1 hc.le)]
      exact Nat.succ_le_iff
    have hle (q : Fin (m + 1)) (hq : ∀ i : Fin m, e i < r ↔ i.val < q.val) :
        a.val q.castSucc ≤ t := by
      induction q using Fin.cases with
      | zero =>
        change (a.val 0 : ℝ) ≤ (t : ℝ)
        rw [ha0]
        exact t.property.1
      | succ i =>
        change (a.val i.succ.castSucc : ℝ) ≤ (t : ℝ)
        rw [Fin.castSucc_succ, has, htick]
        exact (hq i).2 (Nat.lt_succ_self _)
    have hafter (q : Fin (m + 2)) (hpq : p.castSucc < q) : t < a.val q := by
      induction q using Fin.lastCases with
      | last =>
        change (t : ℝ) < (a.val (Fin.last (m + 1)) : ℝ)
        rwa [haT]
      | cast q =>
        induction q using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ hpq).elim
        | succ i =>
          change (t : ℝ) < (a.val i.succ.castSucc : ℝ)
          rw [Fin.castSucc_succ, has, lt_iff_not_ge, htick]
          intro hi
          have h := (hprefix i).1 hi
          change n < i.val + 1 at hpq
          omega
    rw [timeMeshStep_eq_of_rank _ _ _ _ _ (hle p hprefix) hafter]
    simp only [z, Fin.lastCases_castSucc]
    change w r = v p
    have hmark (q : Fin (m + 1)) (hq : ∀ i : Fin m, e i < r ↔ i.val < q.val) :
        w r = v q := by
      induction q using Fin.cases with
      | zero =>
        symm
        apply eq_of_no_grid_changes w (Nat.zero_le r)
        intro i _ hir
        by_contra hi
        have hiJ : i ∈ J := mem_gridChangeIndices.mpr ⟨hir.trans_le hr, hi⟩
        obtain ⟨j, rfl⟩ := he_surj hiJ
        exact (Nat.not_lt_zero _ ((hq j).1 hir))
      | succ j =>
        symm
        apply eq_of_no_grid_changes w (Nat.succ_le_iff.2 ((hq j).2 (Nat.lt_succ_self _)))
        intro i hij hir
        by_contra hi
        have hiJ : i ∈ J := mem_gridChangeIndices.mpr ⟨hir.trans_le hr, hi⟩
        obtain ⟨l, rfl⟩ := he_surj hiJ
        have hgl : j < l := e.lt_iff_lt.mp (Nat.lt_of_succ_le hij)
        have hpl := (hq l).1 hir
        change l.val < j.val + 1 at hpl
        change j.val < l.val at hgl
        omega
    exact hmark p hprefix

end Rhone.MarkovChain
