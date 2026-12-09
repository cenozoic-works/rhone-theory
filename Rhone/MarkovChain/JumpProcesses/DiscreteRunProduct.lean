/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Data.Finset.Sort
public import Rhone.MarkovChain.LumpingTrajectory

/-! # Transition products along certified finite runs -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory Finset

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
def runStart (h : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => runStart h i + (h i + 1)

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem runStart_strictMono (h : ℕ → ℕ) : StrictMono (runStart h) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [runStart]
  omega

private theorem runStart_congr {h g : ℕ → ℕ} {k : ℕ} (hh : ∀ j < k, h j = g j) :
    runStart h k = runStart g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [runStart, runStart, ih (fun j hj => hh j (hj.trans (Nat.lt_succ_self k))),
      hh k (Nat.lt_succ_self k)]

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem exists_runStart_interval (h : ℕ → ℕ) {t k : ℕ}
    (ht : t ≤ runStart h k + h k) :
    ∃ i ≤ k, runStart h i ≤ t ∧ t ≤ runStart h i + h i := by
  induction k with
  | zero => exact ⟨0, le_rfl, Nat.zero_le _, ht⟩
  | succ k ih =>
    by_cases hx : runStart h (k + 1) ≤ t
    · exact ⟨k + 1, le_rfl, hx, ht⟩
    · have hk : t ≤ runStart h k + h k := by
        rw [runStart] at hx
        omega
      obtain ⟨i, hi, hlo, hhi⟩ := ih hk
      exact ⟨i, Nat.le_succ_of_le hi, hlo, hhi⟩

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem exists_certified_runs {S : Type*} (w : ℕ → S) (N : ℕ) :
    ∃ (z : ℕ → S) (h : ℕ → ℕ) (k : ℕ), k ≤ N ∧ runStart h k + h k = N ∧
      (∀ i < k, z i ≠ z (i + 1)) ∧
      ∀ i ≤ k, ∀ t, runStart h i ≤ t → t ≤ runStart h i + h i → w t = z i := by
  classical
  induction N with
  | zero =>
    refine ⟨fun _ => w 0, fun _ => 0, 0, le_rfl, rfl, ?_, ?_⟩
    · exact fun i hi => (Nat.not_lt_zero i hi).elim
    · intro i hi t _ ht
      have hi0 := Nat.le_zero.mp hi
      subst i
      have ht0 : t = 0 := Nat.le_zero.mp ht
      simp [ht0]
  | succ N ih =>
    obtain ⟨z, h, k, hk, hEnd, hStep, hw⟩ := ih
    have hlast : w N = z k := hw k le_rfl N (by omega) hEnd.ge
    by_cases hs : w (N + 1) = w N
    · let g j := if j = k then h k + 1 else h j
      have hstart (j : ℕ) (hj : j ≤ k) : runStart g j = runStart h j :=
        runStart_congr fun i hi => ite_eq_right (ne_of_lt (hi.trans_le hj))
      refine ⟨z, g, k, Nat.le_succ_of_le hk, ?_, hStep, ?_⟩
      · rw [hstart k le_rfl]
        simp only [g, ite_true]
        omega
      · intro i hi t hlo hhi
        rw [hstart i hi] at hlo hhi
        rcases lt_or_eq_of_le hi with hi' | heq
        · exact hw i hi t hlo (by simpa only [g, ite_eq_right hi'.ne] using hhi)
        · subst i
          simp only [g, ite_true] at hhi
          by_cases ht : t = N + 1
          · rw [ht, hs, hlast]
          · exact hw k le_rfl t hlo (by omega)
    · let g j := if j = k + 1 then 0 else h j
      let y j := if j = k + 1 then w (N + 1) else z j
      have hstart (j : ℕ) (hj : j ≤ k + 1) : runStart g j = runStart h j :=
        runStart_congr fun i hi => ite_eq_right (ne_of_lt (hi.trans_le hj))
      have hnew : runStart g (k + 1) = N + 1 := by
        rw [hstart (k + 1) le_rfl, runStart]
        omega
      refine ⟨y, g, k + 1, Nat.succ_le_succ hk, ?_, ?_, ?_⟩
      · simp [hnew, g]
      · intro i hi
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi' | heq
        · have hi'' : i + 1 ≠ k + 1 := by omega
          simp only [y, ite_eq_right hi.ne, ite_eq_right hi'']
          exact hStep i hi'
        · subst i
          simp [y, ← hlast, Ne.symm hs]
      · intro i hi t hlo hhi
        rcases lt_or_eq_of_le hi with hi' | heq
        · rw [hstart i hi] at hlo hhi
          simp only [g, y, ite_eq_right hi'.ne] at hhi ⊢
          exact hw i (Nat.lt_succ_iff.mp hi') t hlo hhi
        · subst i
          simp only [hnew, g, ite_true, add_zero] at hlo hhi
          have ht : t = N + 1 := le_antisymm hhi hlo
          simp [y, ht]

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem certified_run_change_iff {S : Type*} (w z : ℕ → S) (h : ℕ → ℕ) (k : ℕ)
    (hw : ∀ i ≤ k, ∀ t, runStart h i ≤ t → t ≤ runStart h i + h i → w t = z i)
    (hz : ∀ i < k, z i ≠ z (i + 1)) {t : ℕ} (ht : t < runStart h k + h k) :
    w t ≠ w (t + 1) ↔ ∃ i < k, t = runStart h i + h i := by
  constructor
  · intro hne
    obtain ⟨i, hi, hlo, hhi⟩ := exists_runStart_interval h ht.le
    have he : t = runStart h i + h i := by
      by_contra! hh
      have hn : t + 1 ≤ runStart h i + h i := by omega
      exact hne ((hw i hi t hlo hhi).trans (hw i hi (t + 1) (by omega) hn).symm)
    have hik : i < k := by
      by_contra! hki
      have hik : i = k := le_antisymm hi hki
      subst i
      omega
    exact ⟨i, hik, he⟩
  · rintro ⟨i, hi, rfl⟩
    have h1 := hw i hi.le (runStart h i + h i) (Nat.le_add_right _ _) le_rfl
    have h2 := hw (i + 1) (Nat.succ_le_of_lt hi) (runStart h (i + 1)) le_rfl
      (Nat.le_add_right _ _)
    rw [h1, show runStart h i + h i + 1 = runStart h (i + 1) by
      simp only [runStart, Nat.add_assoc], h2]
    exact hz i hi

private theorem certified_run_change_image {S : Type*} [DecidableEq S]
    (w z : ℕ → S) (h : ℕ → ℕ) {k N : ℕ}
    (hN : runStart h k + h k = N)
    (hw : ∀ i ≤ k, ∀ t, runStart h i ≤ t → t ≤ runStart h i + h i → w t = z i)
    (hz : ∀ i < k, z i ≠ z (i + 1)) :
    (range k).image (fun i => runStart h i + h i) =
      (range N).filter (fun t => w t ≠ w (t + 1)) := by
  ext t
  rw [mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' := mem_range.mp hi
    have hle := (runStart_strictMono h).monotone (Nat.succ_le_of_lt hi')
    have hlt : runStart h i + h i < N := by
      rw [runStart] at hle
      omega
    exact ⟨hlt, (certified_run_change_iff w z h k hw hz (hN ▸ hlt)).2 ⟨i, hi', rfl⟩⟩
  · rintro ⟨ht, hne⟩
    obtain ⟨i, hi, heq⟩ := (certified_run_change_iff w z h k hw hz
      (hN ▸ ht)).1 hne
    exact ⟨i, mem_range.mpr hi, heq.symm⟩

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem runEnd_strictMono (h : ℕ → ℕ) : StrictMono (fun i => runStart h i + h i) := by
  intro i j hij
  change runStart h i + h i < runStart h j + h j
  have h := (runStart_strictMono h) (Nat.succ_lt_succ hij)
  simp only [runStart] at h
  omega

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem certified_runs_unique {S : Type*} (w z y : ℕ → S) (h g : ℕ → ℕ) {k l N : ℕ}
    (hh : runStart h k + h k = N) (hg : runStart g l + g l = N)
    (hw : ∀ i ≤ k, ∀ t, runStart h i ≤ t → t ≤ runStart h i + h i → w t = z i)
    (hv : ∀ i ≤ l, ∀ t, runStart g i ≤ t → t ≤ runStart g i + g i → w t = y i)
    (hz : ∀ i < k, z i ≠ z (i + 1)) (hy : ∀ i < l, y i ≠ y (i + 1)) :
    k = l ∧ ∀ i ≤ k, z i = y i ∧ h i = g i := by
  classical
  let B := (range N).filter (fun t => w t ≠ w (t + 1))
  have hBI : (range k).image (fun i => runStart h i + h i) = B :=
    certified_run_change_image w z h hh hw hz
  have hBJ : (range l).image (fun i => runStart g i + g i) = B :=
    certified_run_change_image w y g hg hv hy
  have hck : B.card = k := by
    rw [← hBI, card_image_of_injective _ (runEnd_strictMono h).injective, card_range]
  have hcl : B.card = l := by
    rw [← hBJ, card_image_of_injective _ (runEnd_strictMono g).injective, card_range]
  have heq : k = l := hck.symm.trans hcl
  clear hcl
  subst l
  refine ⟨rfl, ?_⟩
  have hE : ∀ i < k, runStart h i + h i = runStart g i + g i := by
    have hr : (fun i : Fin k => runStart h i + h i) = B.orderEmbOfFin hck := by
      apply orderEmbOfFin_unique hck _ ((runEnd_strictMono h).comp Fin.val_strictMono)
      intro i
      rw [← hBI]
      exact mem_image.mpr ⟨i, mem_range.mpr i.isLt, rfl⟩
    have hs : (fun i : Fin k => runStart g i + g i) = B.orderEmbOfFin hck := by
      apply orderEmbOfFin_unique hck _ ((runEnd_strictMono g).comp Fin.val_strictMono)
      intro i
      rw [← hBJ]
      exact mem_image.mpr ⟨i, mem_range.mpr i.isLt, rfl⟩
    exact fun i hi => congrFun (hr.trans hs.symm) ⟨i, hi⟩
  have hStart : ∀ i ≤ k, runStart h i = runStart g i := by
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      have he := hE i (Nat.lt_of_succ_le hi)
      simp only [runStart]
      omega
  intro i hi
  have he := hStart i hi
  have hEnd : runStart h i + h i = runStart g i + g i := by
    rcases lt_or_eq_of_le hi with hlt | hi
    · exact hE i hlt
    · subst i
      exact hh.trans hg.symm
  refine ⟨?_, by omega⟩
  rw [← hw i hi (runStart h i) le_rfl (Nat.le_add_right _ _), he]
  exact hv i hi (runStart g i) le_rfl (Nat.le_add_right _ _)

private theorem prod_within_run {S M : Type*} [CommMonoid M] (P : S → S → M)
    (w : ℕ → S) (s d : ℕ) (z : S) (hw : ∀ t, s ≤ t → t ≤ s + d → w t = z) :
    (∏ j ∈ range d, P (w (s + j)) (w (s + j + 1))) = P z z ^ d := by
  calc
    _ = ∏ _j ∈ range d, P z z := by
      apply prod_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [hw _ (by omega) (by omega), hw _ (by omega) (by omega)]
    _ = _ := by simp

private theorem prod_range_runStart {S M : Type*} [CommMonoid M] (P : S → S → M)
    (w z : ℕ → S) (h : ℕ → ℕ) (k : ℕ)
    (hw : ∀ i ≤ k, ∀ t, runStart h i ≤ t → t ≤ runStart h i + h i → w t = z i) :
    (∏ j ∈ range (runStart h k), P (w j) (w (j + 1))) =
      ∏ i ∈ range k, P (z i) (z i) ^ h i * P (z i) (z (i + 1)) := by
  induction k with
  | zero => simp [runStart]
  | succ k ih =>
    have hall := ih fun i hi => hw i (Nat.le_succ_of_le hi)
    have hself := prod_within_run P w (runStart h k) (h k) (z k) (hw k (Nat.le_succ k))
    have hsrc : w (runStart h k + h k) = z k :=
      hw k (Nat.le_succ k) _ (Nat.le_add_right _ _) le_rfl
    have hdst : w (runStart h k + h k + 1) = z (k + 1) := by
      have hdst := hw (k + 1) le_rfl (runStart h (k + 1)) le_rfl (Nat.le_add_right _ _)
      simpa only [runStart, Nat.add_assoc] using hdst
    rw [runStart, prod_range_add, prod_range_succ, hall, hself, hsrc, hdst, prod_range_succ]

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem prod_range_certified_runs {S M : Type*} [CommMonoid M] (P : S → S → M)
    (w z : ℕ → S) (h : ℕ → ℕ) (k : ℕ)
    (hw : ∀ i ≤ k, ∀ t, runStart h i ≤ t → t ≤ runStart h i + h i → w t = z i) :
    (∏ j ∈ range (runStart h k + h k), P (w j) (w (j + 1))) =
      (∏ i ∈ range k, P (z i) (z i) ^ h i * P (z i) (z (i + 1))) *
        P (z k) (z k) ^ h k := by
  rw [prod_range_add, prod_range_runStart _ _ _ _ _ hw, prod_within_run _ _ _ _ _ (hw k le_rfl)]

namespace FinChain

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem pathLaw_real_cylinder_certified_runs {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] (C : FinChain S) (x : S)
    (w z : ℕ → S) (h : ℕ → ℕ) (k : ℕ)
    (hw : ∀ i ≤ k, ∀ t, runStart h i ≤ t → t ≤ runStart h i + h i → w t = z i) :
    (C.pathLaw x).real {p | ∀ t ≤ runStart h k + h k, p t = w t} =
      (if x = z 0 then 1 else 0) *
        (∏ i ∈ range k, C.P (z i) (z i) ^ h i * C.P (z i) (z (i + 1))) *
        C.P (z k) (z k) ^ h k := by
  have h0 : w 0 = z 0 := hw 0 (Nat.zero_le _) 0 le_rfl (Nat.zero_le _)
  rw [C.pathLaw_real_cylinder, h0]
  have hp := prod_range_certified_runs (fun a b => C.P a b) w z h k hw
  rw [hp, mul_assoc]

end FinChain

end Rhone.MarkovChain
