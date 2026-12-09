/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Rhone.Statistics.EValues.CompositeNullBetting
public import Rhone.Statistics.EValues.BallEnclosure
public import Rhone.Statistics.InformationLimits.RecombinationMixing

/-!
# Achaz SFS neutrality tests, SweepFinder CLR, and renewal-resetting stride-thinned CLR e-values

Source: tajima1989; fay_wu2000; zeng2006_e; achaz2009_sfs; nielsen2005_clr. -/

@[expose] public section

open scoped BigOperators
open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.DependentPairedTest
open Rhone.Statistics.EValues
open Rhone.Statistics.InformationLimits

namespace Rhone.Statistics.SelectionScans.SfsNeutrality

section AchazFramework

noncomputable def kingmanExpectedSfs (n : ℕ) (θ : ℝ) (i : Fin (n - 1)) : ℝ :=
  θ / ((i.val : ℝ) + 1)

noncomputable def thetaWeighted {n : ℕ} (ω ξ : Fin (n - 1) → ℝ) : ℝ :=
  (∑ i : Fin (n - 1), ω i * ((i.val : ℝ) + 1) * ξ i) / (∑ i : Fin (n - 1), ω i)

noncomputable def achazNum {n : ℕ} (ω ω' ξ : Fin (n - 1) → ℝ) : ℝ :=
  thetaWeighted ω ξ - thetaWeighted ω' ξ

theorem thetaWeighted_kingmanExpectedSfs {n : ℕ} (ω : Fin (n - 1) → ℝ) (θ : ℝ)
    (hω : ∑ i : Fin (n - 1), ω i ≠ 0) :
    thetaWeighted ω (kingmanExpectedSfs n θ) = θ := by
  unfold thetaWeighted kingmanExpectedSfs
  have hnum :
      ∑ i : Fin (n - 1), ω i * ((i.val : ℝ) + 1) * (θ / ((i.val : ℝ) + 1)) =
      (∑ i : Fin (n - 1), ω i) * θ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ((i.val : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hi]
  rw [hnum, mul_div_cancel_left₀ θ hω]

theorem achazNum_kingmanExpectedSfs_eq_zero {n : ℕ} (ω ω' : Fin (n - 1) → ℝ) (θ : ℝ)
    (hω : ∑ i : Fin (n - 1), ω i ≠ 0) (hω' : ∑ i : Fin (n - 1), ω' i ≠ 0) :
    achazNum ω ω' (kingmanExpectedSfs n θ) = 0 := by
  unfold achazNum
  rw [thetaWeighted_kingmanExpectedSfs ω θ hω, thetaWeighted_kingmanExpectedSfs ω' θ hω', sub_self]

noncomputable def wWatterson {n : ℕ} (i : Fin (n - 1)) : ℝ :=
  1 / ((i.val : ℝ) + 1)

def wTajima (n : ℕ) (i : Fin (n - 1)) : ℝ :=
  (n : ℝ) - ((i.val : ℝ) + 1)

def wFayWu {n : ℕ} (i : Fin (n - 1)) : ℝ :=
  (i.val : ℝ) + 1

def wZengL {n : ℕ} (_i : Fin (n - 1)) : ℝ :=
  1

def wFuLi {n : ℕ} (i : Fin (n - 1)) : ℝ :=
  if i.val = 0 then 1 else 0

def wAchazPiNoSing (n : ℕ) (i : Fin (n - 1)) : ℝ :=
  if i.val = 0 then 0 else (n : ℝ) - ((i.val : ℝ) + 1)

noncomputable def wAchazWNoSing {n : ℕ} (i : Fin (n - 1)) : ℝ :=
  if i.val = 0 then 0 else 1 / ((i.val : ℝ) + 1)

def wAchazYStar1 (n : ℕ) (i : Fin (n - 1)) : ℝ :=
  if i.val = 0 ∨ i.val + 1 = n - 1 then 0 else (n : ℝ) - ((i.val : ℝ) + 1)

noncomputable def wAchazYStar2 (n : ℕ) (i : Fin (n - 1)) : ℝ :=
  if i.val = 0 ∨ i.val + 1 = n - 1 then 0 else 1 / ((i.val : ℝ) + 1)

private theorem sum_fin_add_one (m : ℕ) :
    ∑ i : Fin m, ((i.val : ℝ) + 1) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    rw [ih]
    ring

theorem sum_wWatterson_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < ∑ i : Fin (n - 1), wWatterson (n := n) i := by
  have hne : (Finset.univ : Finset (Fin (n - 1))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine Finset.sum_pos (fun i _ => ?_) hne
  unfold wWatterson
  positivity

theorem sum_wFayWu_eq {n : ℕ} (hn : 3 ≤ n) :
    ∑ i : Fin (n - 1), wFayWu (n := n) i = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  unfold wFayWu
  rw [sum_fin_add_one (n - 1)]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    simp
  rw [hcast]
  ring

theorem sum_wTajima_eq {n : ℕ} (hn : 3 ≤ n) :
    ∑ i : Fin (n - 1), wTajima n i = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  unfold wTajima
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hf : ∑ i : Fin (n - 1), ((i.val : ℝ) + 1) = (n : ℝ) * ((n : ℝ) - 1) / 2 :=
    sum_wFayWu_eq hn
  rw [hf]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    simp
  rw [hcast]
  ring

theorem sum_wZengL_eq {n : ℕ} (hn : 3 ≤ n) :
    ∑ i : Fin (n - 1), wZengL (n := n) i = (n : ℝ) - 1 := by
  unfold wZengL
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub (by omega : 1 ≤ n)]
  simp

theorem sum_wFuLi_eq {n : ℕ} (hn : 3 ≤ n) :
    ∑ i : Fin (n - 1), wFuLi (n := n) i = 1 := by
  unfold wFuLi
  let i0 : Fin (n - 1) := ⟨0, by omega⟩
  have hEq :
      ∑ i : Fin (n - 1), (if i.val = 0 then (1 : ℝ) else 0) =
      ∑ i : Fin (n - 1), (if i = i0 then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : i.val = 0 ↔ i = i0 := by
      constructor
      · intro h; exact Fin.ext h
      · intro h; simp [h, i0]
    simp [hiff]
  rw [hEq]
  simp

theorem sum_wAchazPiNoSing_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < ∑ i : Fin (n - 1), wAchazPiNoSing n i := by
  refine Finset.sum_pos' (fun i _ => ?_) ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
  · unfold wAchazPiNoSing
    split_ifs
    · exact le_rfl
    · have hi : (i.val : ℝ) + 1 < (n : ℝ) := by
        exact_mod_cast (show i.val + 1 < n by omega)
      linarith
  · unfold wAchazPiNoSing
    have hne : (1 : ℕ) ≠ 0 := by decide
    simp only [hne, ↓reduceIte, Nat.cast_one]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith

theorem sum_wAchazWNoSing_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < ∑ i : Fin (n - 1), wAchazWNoSing (n := n) i := by
  refine Finset.sum_pos' (fun i _ => ?_) ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
  · unfold wAchazWNoSing
    split_ifs
    · exact le_rfl
    · positivity
  · unfold wAchazWNoSing
    have hne : (1 : ℕ) ≠ 0 := by decide
    simp only [hne, ↓reduceIte, Nat.cast_one]
    norm_num

theorem sum_wAchazPiNoSing_eq {n : ℕ} (hn : 3 ≤ n) :
    ∑ i : Fin (n - 1), wAchazPiNoSing n i = ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 := by
  have hdiff : ∀ i : Fin (n - 1),
      wAchazPiNoSing n i = wTajima n i - ((n : ℝ) - 1) * wFuLi (n := n) i := by
    intro i
    unfold wAchazPiNoSing wTajima wFuLi
    by_cases h0 : i.val = 0
    · simp [h0]
    · simp [h0]
  simp_rw [hdiff]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_wTajima_eq hn, sum_wFuLi_eq hn]
  ring

theorem sum_wAchazWNoSing_eq {n : ℕ} (hn : 3 ≤ n) :
    ∑ i : Fin (n - 1), wAchazWNoSing (n := n) i =
      (∑ i : Fin (n - 1), wWatterson (n := n) i) - 1 := by
  have hdiff : ∀ i : Fin (n - 1),
      wAchazWNoSing (n := n) i = wWatterson (n := n) i - wFuLi (n := n) i := by
    intro i
    unfold wAchazWNoSing wWatterson wFuLi
    by_cases h0 : i.val = 0
    · simp [h0]
    · simp [h0]
  simp_rw [hdiff]
  rw [Finset.sum_sub_distrib, sum_wFuLi_eq hn]

theorem sum_wAchazYStar1_pos {n : ℕ} (hn : 4 ≤ n) :
    0 < ∑ i : Fin (n - 1), wAchazYStar1 n i := by
  refine Finset.sum_pos' (fun i _ => ?_) ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
  · unfold wAchazYStar1
    split_ifs
    · exact le_rfl
    · have hi : (i.val : ℝ) + 1 < (n : ℝ) := by
        exact_mod_cast (show i.val + 1 < n by omega)
      linarith
  · unfold wAchazYStar1
    have hcond : ¬ ((1 : ℕ) = 0 ∨ 1 + 1 = n - 1) := by omega
    simp only [hcond, ↓reduceIte, Nat.cast_one]
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith

theorem sum_wAchazYStar2_pos {n : ℕ} (hn : 4 ≤ n) :
    0 < ∑ i : Fin (n - 1), wAchazYStar2 n i := by
  refine Finset.sum_pos' (fun i _ => ?_) ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
  · unfold wAchazYStar2
    split_ifs
    · exact le_rfl
    · positivity
  · unfold wAchazYStar2
    have hcond : ¬ ((1 : ℕ) = 0 ∨ 1 + 1 = n - 1) := by omega
    simp only [hcond, ↓reduceIte, Nat.cast_one]
    norm_num

noncomputable def tajimaDNum (n : ℕ) (ξ : Fin (n - 1) → ℝ) : ℝ :=
  achazNum (wTajima n) wWatterson ξ

noncomputable def fayWuHNum (n : ℕ) (ξ : Fin (n - 1) → ℝ) : ℝ :=
  achazNum (wTajima n) wFayWu ξ

noncomputable def zengENum (n : ℕ) (ξ : Fin (n - 1) → ℝ) : ℝ :=
  achazNum wZengL wWatterson ξ

noncomputable def fuLiDNum (n : ℕ) (ξ : Fin (n - 1) → ℝ) : ℝ :=
  achazNum wWatterson wFuLi ξ

/-- Source: achaz2009_sfs. -/
noncomputable def achazYNum (n : ℕ) (ξ : Fin (n - 1) → ℝ) : ℝ :=
  achazNum (wAchazPiNoSing n) wAchazWNoSing ξ

/- Compatibility alias for unfolded `achazYNum`; true folded Y* excluding both singletons (i = 1)
and (n - 1)-tons (i = n - 1) (`achaz2009_sfs`) is `achazYStarFoldedNum`. -/
noncomputable abbrev achazYStarNum (n : ℕ) (ξ : Fin (n - 1) → ℝ) : ℝ :=
  achazYNum n ξ

theorem achazYStarNum_eq_achazYNum (n : ℕ) (ξ : Fin (n - 1) → ℝ) :
    achazYStarNum n ξ = achazYNum n ξ := rfl

/-- Source: achaz2009_sfs. -/
noncomputable def achazYStarFoldedNum (n : ℕ) (ξ : Fin (n - 1) → ℝ) : ℝ :=
  achazNum (wAchazYStar1 n) (wAchazYStar2 n) ξ

theorem tajimaDNum_kingman_eq_zero {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) :
    tajimaDNum n (kingmanExpectedSfs n θ) = 0 := by
  refine achazNum_kingmanExpectedSfs_eq_zero (wTajima n) wWatterson θ ?_ ?_
  · rw [sum_wTajima_eq hn]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  · exact ne_of_gt (sum_wWatterson_pos hn)

theorem fayWuHNum_kingman_eq_zero {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) :
    fayWuHNum n (kingmanExpectedSfs n θ) = 0 := by
  refine achazNum_kingmanExpectedSfs_eq_zero (wTajima n) wFayWu θ ?_ ?_
  · rw [sum_wTajima_eq hn]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  · rw [sum_wFayWu_eq hn]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith

theorem zengENum_kingman_eq_zero {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) :
    zengENum n (kingmanExpectedSfs n θ) = 0 := by
  refine achazNum_kingmanExpectedSfs_eq_zero wZengL wWatterson θ ?_ ?_
  · rw [sum_wZengL_eq hn]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  · exact ne_of_gt (sum_wWatterson_pos hn)

theorem fuLiDNum_kingman_eq_zero {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) :
    fuLiDNum n (kingmanExpectedSfs n θ) = 0 := by
  refine achazNum_kingmanExpectedSfs_eq_zero wWatterson wFuLi θ ?_ ?_
  · exact ne_of_gt (sum_wWatterson_pos hn)
  · rw [sum_wFuLi_eq hn]
    norm_num

theorem achazYNum_kingman_eq_zero {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) :
    achazYNum n (kingmanExpectedSfs n θ) = 0 := by
  exact achazNum_kingmanExpectedSfs_eq_zero (wAchazPiNoSing n) wAchazWNoSing θ
    (ne_of_gt (sum_wAchazPiNoSing_pos hn)) (ne_of_gt (sum_wAchazWNoSing_pos hn))

theorem achazYStarNum_kingman_eq_zero {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) :
    achazYStarNum n (kingmanExpectedSfs n θ) = 0 :=
  achazYNum_kingman_eq_zero hn θ

theorem achazYStarFoldedNum_kingman_eq_zero {n : ℕ} (hn : 4 ≤ n) (θ : ℝ) :
    achazYStarFoldedNum n (kingmanExpectedSfs n θ) = 0 := by
  exact achazNum_kingmanExpectedSfs_eq_zero (wAchazYStar1 n) (wAchazYStar2 n) θ
    (ne_of_gt (sum_wAchazYStar1_pos hn)) (ne_of_gt (sum_wAchazYStar2_pos hn))

theorem achazYStarFolded_kingman_zero {n : ℕ} (hn : 4 ≤ n) (θ : ℝ) :
    achazYStarFoldedNum n (kingmanExpectedSfs n θ) = 0 :=
  achazYStarFoldedNum_kingman_eq_zero hn θ

end AchazFramework

section PerturbationAndSeparation

def perturbSingleton {n : ℕ} (ξ : Fin (n - 1) → ℝ) (Δ : ℝ) (i : Fin (n - 1)) : ℝ :=
  if i.val = 0 then ξ i + Δ else ξ i

def perturbHighFreq {n : ℕ} (ξ : Fin (n - 1) → ℝ) (Δ : ℝ) (i : Fin (n - 1)) : ℝ :=
  if i.val + 1 = n - 1 then ξ i + Δ else ξ i

private theorem thetaWeighted_perturb_coord {n : ℕ} (ω ξ : Fin (n - 1) → ℝ)
    (k : Fin (n - 1)) (Δ : ℝ) :
    thetaWeighted ω (fun i => if i = k then ξ i + Δ else ξ i) - thetaWeighted ω ξ =
      (ω k * ((k.val : ℝ) + 1) * Δ) / (∑ i : Fin (n - 1), ω i) := by
  unfold thetaWeighted
  rw [← sub_div]
  congr 1
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin (n - 1),
      ω i * ((i.val : ℝ) + 1) * (if i = k then ξ i + Δ else ξ i) -
        ω i * ((i.val : ℝ) + 1) * ξ i =
      if i = k then ω k * ((k.val : ℝ) + 1) * Δ else 0 := by
    intro i
    by_cases hi : i = k
    · subst hi
      simp
      ring
    · simp [hi]
  simp_rw [hterm]
  simp

private theorem perturbSingleton_eq_coord {n : ℕ} (hn : 2 ≤ n) (ξ : Fin (n - 1) → ℝ) (Δ : ℝ) :
    perturbSingleton ξ Δ =
      fun i : Fin (n - 1) => if i = ⟨0, by omega⟩ then ξ i + Δ else ξ i := by
  funext i
  unfold perturbSingleton
  have hiff : i.val = 0 ↔ i = ⟨0, by omega⟩ := by
    constructor
    · intro h; exact Fin.ext h
    · intro h; simp [h]
  simp [hiff]

private theorem perturbHighFreq_eq_coord {n : ℕ} (hn : 2 ≤ n) (ξ : Fin (n - 1) → ℝ) (Δ : ℝ) :
    perturbHighFreq ξ Δ =
      fun i : Fin (n - 1) => if i = ⟨n - 2, by omega⟩ then ξ i + Δ else ξ i := by
  funext i
  unfold perturbHighFreq
  have hiff : i.val + 1 = n - 1 ↔ i = ⟨n - 2, by omega⟩ := by
    constructor
    · intro h
      apply Fin.ext
      dsimp only
      omega
    · intro h
      rw [h]
      dsimp only
      omega
  simp [hiff]

private theorem harmonic_gt_one :
    ∀ m : ℕ, 2 ≤ m → (1 : ℝ) < ∑ i : Fin m, (1 : ℝ) / ((i.val : ℝ) + 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Fin.sum_univ_two]
    norm_num
  | succ k hk ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith

private theorem harmonic_lt_self :
    ∀ m : ℕ, 2 ≤ m → ∑ i : Fin m, (1 : ℝ) / ((i.val : ℝ) + 1) < (m : ℝ) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Fin.sum_univ_two]
    norm_num
  | succ k hk ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlt : (1 : ℝ) / ((k : ℝ) + 1) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith

private theorem harmonic_lt_half_succ :
    ∀ m : ℕ, 3 ≤ m → ∑ i : Fin m, (1 : ℝ) / ((i.val : ℝ) + 1) < ((m : ℝ) + 1) / 2 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Fin.sum_univ_three]
    norm_num
  | succ k hk ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlt : (1 : ℝ) / ((k : ℝ) + 1) < 1 / 2 := by
      rw [one_div_lt_one_div (by linarith) (by norm_num)]
      linarith
    linarith

theorem achazYNum_singleton_invariant {n : ℕ} (ξ : Fin (n - 1) → ℝ) (Δ : ℝ) :
    achazYNum n (perturbSingleton ξ Δ) = achazYNum n ξ := by
  unfold achazYNum achazNum thetaWeighted
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold wAchazPiNoSing perturbSingleton
    split_ifs <;> simp
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold wAchazWNoSing perturbSingleton
    split_ifs <;> simp

theorem achazYStar_singleton_invariant {n : ℕ} (ξ : Fin (n - 1) → ℝ) (Δ : ℝ) :
    achazYStarNum n (perturbSingleton ξ Δ) = achazYStarNum n ξ :=
  achazYNum_singleton_invariant ξ Δ

theorem achazYStarFolded_singleton_invariant {n : ℕ} (ξ : Fin (n - 1) → ℝ) (Δ : ℝ) :
    achazYStarFoldedNum n (perturbSingleton ξ Δ) = achazYStarFoldedNum n ξ := by
  unfold achazYStarFoldedNum achazNum thetaWeighted
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold wAchazYStar1 perturbSingleton
    by_cases h0 : i.val = 0 <;> simp [h0]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold wAchazYStar2 perturbSingleton
    by_cases h0 : i.val = 0 <;> simp [h0]

theorem achazYStarFolded_ancestral_error_invariant {n : ℕ} (ξ : Fin (n - 1) → ℝ) (Δ : ℝ) :
    achazYStarFoldedNum n (perturbHighFreq ξ Δ) = achazYStarFoldedNum n ξ := by
  unfold achazYStarFoldedNum achazNum thetaWeighted
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold wAchazYStar1 perturbHighFreq
    by_cases hhi : i.val + 1 = n - 1 <;> simp [hhi]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold wAchazYStar2 perturbHighFreq
    by_cases hhi : i.val + 1 = n - 1 <;> simp [hhi]

theorem achazYStarFolded_both_ends_invariant {n : ℕ} (ξ : Fin (n - 1) → ℝ) (Δ₁ Δ₂ : ℝ) :
    achazYStarFoldedNum n (perturbHighFreq (perturbSingleton ξ Δ₁) Δ₂) =
      achazYStarFoldedNum n ξ := by
  rw [achazYStarFolded_ancestral_error_invariant, achazYStarFolded_singleton_invariant]

theorem achazYNum_biased_neg_by_highFreq_errors {n : ℕ} (hn : 4 ≤ n)
    (ξ : Fin (n - 1) → ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    achazYNum n (perturbHighFreq ξ Δ) < achazYNum n ξ := by
  have hn3 : 3 ≤ n := by omega
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hH'_pos : 0 < ∑ i : Fin (n - 1), wAchazWNoSing (n := n) i :=
    sum_wAchazWNoSing_pos hn3
  have hcast2 : ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast
    ring
  have hne0 : n - 2 ≠ 0 := by omega
  have hdiff :
      achazYNum n (perturbHighFreq ξ Δ) - achazYNum n ξ =
      (2 / ((n : ℝ) - 2) - 1 / (∑ i : Fin (n - 1), wAchazWNoSing (n := n) i)) * Δ := by
    unfold achazYNum achazNum
    have hsub :
        (thetaWeighted (wAchazPiNoSing n) (perturbHighFreq ξ Δ) -
          thetaWeighted wAchazWNoSing (perturbHighFreq ξ Δ)) -
        (thetaWeighted (wAchazPiNoSing n) ξ - thetaWeighted wAchazWNoSing ξ) =
        (thetaWeighted (wAchazPiNoSing n) (perturbHighFreq ξ Δ) -
          thetaWeighted (wAchazPiNoSing n) ξ) -
        (thetaWeighted wAchazWNoSing (perturbHighFreq ξ Δ) -
          thetaWeighted wAchazWNoSing ξ) := by
      ring
    rw [hsub, perturbHighFreq_eq_coord (by omega : 2 ≤ n)]
    rw [thetaWeighted_perturb_coord, thetaWeighted_perturb_coord]
    rw [sum_wAchazPiNoSing_eq hn3]
    simp only [wAchazPiNoSing, wAchazWNoSing, hne0, ↓reduceIte]
    rw [hcast2]
    field_simp [ne_of_gt hn1_pos, ne_of_gt hn2_pos, ne_of_gt hH'_pos]
    ring
  have hH'_lt : ∑ i : Fin (n - 1), wAchazWNoSing (n := n) i < ((n : ℝ) - 2) / 2 := by
    rw [sum_wAchazWNoSing_eq hn3]
    have h1 := harmonic_lt_half_succ (n - 1) (by omega)
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      simp
    have hW_lt : ∑ i : Fin (n - 1), wWatterson (n := n) i < (n : ℝ) / 2 := by
      simpa [wWatterson, hcast] using h1
    linarith
  have hcoeff :
      2 / ((n : ℝ) - 2) < 1 / (∑ i : Fin (n - 1), wAchazWNoSing (n := n) i) := by
    rw [div_lt_div_iff₀ hn2_pos hH'_pos]
    linarith
  have hneg :
      (2 / ((n : ℝ) - 2) - 1 / (∑ i : Fin (n - 1), wAchazWNoSing (n := n) i)) * Δ < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hΔ
  linarith

theorem tajimaDNum_three_eq_zero (ξ : Fin 2 → ℝ) :
    tajimaDNum 3 ξ = 0 := by
  unfold tajimaDNum achazNum thetaWeighted wTajima wWatterson
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num
  ring

theorem tajima_biased_neg_by_singleton_errors {n : ℕ} (hn : 4 ≤ n)
    (ξ : Fin (n - 1) → ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    tajimaDNum n (perturbSingleton ξ Δ) < tajimaDNum n ξ := by
  have hn3 : 3 ≤ n := by omega
  have hdiff :
      tajimaDNum n (perturbSingleton ξ Δ) - tajimaDNum n ξ =
      (2 / (n : ℝ) - 1 / (∑ i : Fin (n - 1), wWatterson (n := n) i)) * Δ := by
    unfold tajimaDNum achazNum
    have hsub :
        (thetaWeighted (wTajima n) (perturbSingleton ξ Δ) -
          thetaWeighted wWatterson (perturbSingleton ξ Δ)) -
        (thetaWeighted (wTajima n) ξ - thetaWeighted wWatterson ξ) =
        (thetaWeighted (wTajima n) (perturbSingleton ξ Δ) - thetaWeighted (wTajima n) ξ) -
        (thetaWeighted wWatterson (perturbSingleton ξ Δ) - thetaWeighted wWatterson ξ) := by
      ring
    rw [hsub, perturbSingleton_eq_coord (by omega : 2 ≤ n)]
    rw [thetaWeighted_perturb_coord, thetaWeighted_perturb_coord]
    rw [sum_wTajima_eq hn3]
    simp only [wTajima, wWatterson, Nat.cast_zero, zero_add, div_one, mul_one, one_mul]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hH_ne : ∑ i : Fin (n - 1), wWatterson (n := n) i ≠ 0 :=
      ne_of_gt (sum_wWatterson_pos hn3)
    field_simp [ne_of_gt hn_pos, hn1_ne, hH_ne]
  have hH_pos : 0 < ∑ i : Fin (n - 1), wWatterson (n := n) i := sum_wWatterson_pos hn3
  have hH_lt : ∑ i : Fin (n - 1), wWatterson (n := n) i < (n : ℝ) / 2 := by
    have h1 := harmonic_lt_half_succ (n - 1) (by omega)
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      simp
    simpa [wWatterson, hcast] using h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcoeff : 2 / (n : ℝ) < 1 / (∑ i : Fin (n - 1), wWatterson (n := n) i) := by
    rw [div_lt_div_iff₀ hn_pos hH_pos]
    linarith
  have hneg : (2 / (n : ℝ) - 1 / (∑ i : Fin (n - 1), wWatterson (n := n) i)) * Δ < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hΔ
  linarith

theorem zengE_fayWuH_quadrant_separation {n : ℕ} (hn : 3 ≤ n)
    (θ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    let ξ_hi := perturbHighFreq (kingmanExpectedSfs n θ) Δ
    let ξ_lo := perturbSingleton (kingmanExpectedSfs n θ) Δ
    (fayWuHNum n ξ_hi < 0 ∧ 0 < zengENum n ξ_hi) ∧
    (zengENum n ξ_lo < 0 ∧ 0 < fayWuHNum n ξ_lo) := by
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hH_pos : 0 < ∑ i : Fin (n - 1), wWatterson (n := n) i := sum_wWatterson_pos hn
  have hH_gt : 1 < ∑ i : Fin (n - 1), wWatterson (n := n) i := by
    simpa [wWatterson] using harmonic_gt_one (n - 1) (by omega)
  have hH_lt : ∑ i : Fin (n - 1), wWatterson (n := n) i < (n : ℝ) - 1 := by
    have h1 := harmonic_lt_self (n - 1) (by omega)
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      simp
    simpa [wWatterson, hcast] using h1
  have hcast2 : ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast
    ring
  have hw_hi : wWatterson (n := n) ⟨n - 2, by omega⟩ = 1 / ((n : ℝ) - 1) := by
    simp [wWatterson, hcast2]
  have hw_lo : wWatterson (n := n) ⟨0, by omega⟩ = 1 := by
    simp [wWatterson]
  have hFay_hi : fayWuHNum n (perturbHighFreq (kingmanExpectedSfs n θ) Δ) < 0 := by
    have h0 := fayWuHNum_kingman_eq_zero hn θ
    have hsub :
        fayWuHNum n (perturbHighFreq (kingmanExpectedSfs n θ) Δ) =
        (thetaWeighted (wTajima n) (perturbHighFreq (kingmanExpectedSfs n θ) Δ) -
          thetaWeighted (wTajima n) (kingmanExpectedSfs n θ)) -
        (thetaWeighted wFayWu (perturbHighFreq (kingmanExpectedSfs n θ) Δ) -
          thetaWeighted wFayWu (kingmanExpectedSfs n θ)) := by
      unfold fayWuHNum achazNum at h0 ⊢
      linarith
    rw [hsub, perturbHighFreq_eq_coord (by omega : 2 ≤ n)]
    rw [thetaWeighted_perturb_coord, thetaWeighted_perturb_coord]
    rw [sum_wTajima_eq hn, sum_wFayWu_eq hn]
    simp only [wTajima, wFayWu]
    rw [hcast2]
    have hval :
        ((n : ℝ) - ((n : ℝ) - 1)) * ((n : ℝ) - 1) * Δ / ((n : ℝ) * ((n : ℝ) - 1) / 2) -
        ((n : ℝ) - 1) * ((n : ℝ) - 1) * Δ / ((n : ℝ) * ((n : ℝ) - 1) / 2) =
        (2 * (2 - (n : ℝ)) / (n : ℝ)) * Δ := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]
      ring
    rw [hval]
    have hneg_num : 2 * (2 - (n : ℝ)) < 0 := by linarith
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hneg_num hn_pos) hΔ
  have hZeng_hi : 0 < zengENum n (perturbHighFreq (kingmanExpectedSfs n θ) Δ) := by
    have h0 := zengENum_kingman_eq_zero hn θ
    have hsub :
        zengENum n (perturbHighFreq (kingmanExpectedSfs n θ) Δ) =
        (thetaWeighted wZengL (perturbHighFreq (kingmanExpectedSfs n θ) Δ) -
          thetaWeighted wZengL (kingmanExpectedSfs n θ)) -
        (thetaWeighted wWatterson (perturbHighFreq (kingmanExpectedSfs n θ) Δ) -
          thetaWeighted wWatterson (kingmanExpectedSfs n θ)) := by
      unfold zengENum achazNum at h0 ⊢
      linarith
    rw [hsub, perturbHighFreq_eq_coord (by omega : 2 ≤ n)]
    rw [thetaWeighted_perturb_coord, thetaWeighted_perturb_coord]
    rw [sum_wZengL_eq hn, hw_hi]
    simp only [wZengL]
    rw [hcast2]
    have hval :
        1 * ((n : ℝ) - 1) * Δ / ((n : ℝ) - 1) -
        1 / ((n : ℝ) - 1) * ((n : ℝ) - 1) * Δ / (∑ i : Fin (n - 1), wWatterson (n := n) i) =
        (1 - 1 / (∑ i : Fin (n - 1), wWatterson (n := n) i)) * Δ := by
      field_simp [ne_of_gt hn1_pos, ne_of_gt hH_pos]
    rw [hval]
    have hinv : 1 / (∑ i : Fin (n - 1), wWatterson (n := n) i) < 1 := by
      rw [div_lt_one hH_pos]
      exact hH_gt
    exact mul_pos (by linarith) hΔ
  have hZeng_lo : zengENum n (perturbSingleton (kingmanExpectedSfs n θ) Δ) < 0 := by
    have h0 := zengENum_kingman_eq_zero hn θ
    have hsub :
        zengENum n (perturbSingleton (kingmanExpectedSfs n θ) Δ) =
        (thetaWeighted wZengL (perturbSingleton (kingmanExpectedSfs n θ) Δ) -
          thetaWeighted wZengL (kingmanExpectedSfs n θ)) -
        (thetaWeighted wWatterson (perturbSingleton (kingmanExpectedSfs n θ) Δ) -
          thetaWeighted wWatterson (kingmanExpectedSfs n θ)) := by
      unfold zengENum achazNum at h0 ⊢
      linarith
    rw [hsub, perturbSingleton_eq_coord (by omega : 2 ≤ n)]
    rw [thetaWeighted_perturb_coord, thetaWeighted_perturb_coord]
    rw [sum_wZengL_eq hn, hw_lo]
    simp only [wZengL, Nat.cast_zero, zero_add, one_mul, mul_one]
    have hval :
        Δ / ((n : ℝ) - 1) - Δ / (∑ i : Fin (n - 1), wWatterson (n := n) i) =
        (1 / ((n : ℝ) - 1) - 1 / (∑ i : Fin (n - 1), wWatterson (n := n) i)) * Δ := by
      ring
    rw [hval]
    have hlt : 1 / ((n : ℝ) - 1) < 1 / (∑ i : Fin (n - 1), wWatterson (n := n) i) := by
      rw [one_div_lt_one_div hn1_pos hH_pos]
      exact hH_lt
    exact mul_neg_of_neg_of_pos (by linarith) hΔ
  have hFay_lo : 0 < fayWuHNum n (perturbSingleton (kingmanExpectedSfs n θ) Δ) := by
    have h0 := fayWuHNum_kingman_eq_zero hn θ
    have hsub :
        fayWuHNum n (perturbSingleton (kingmanExpectedSfs n θ) Δ) =
        (thetaWeighted (wTajima n) (perturbSingleton (kingmanExpectedSfs n θ) Δ) -
          thetaWeighted (wTajima n) (kingmanExpectedSfs n θ)) -
        (thetaWeighted wFayWu (perturbSingleton (kingmanExpectedSfs n θ) Δ) -
          thetaWeighted wFayWu (kingmanExpectedSfs n θ)) := by
      unfold fayWuHNum achazNum at h0 ⊢
      linarith
    rw [hsub, perturbSingleton_eq_coord (by omega : 2 ≤ n)]
    rw [thetaWeighted_perturb_coord, thetaWeighted_perturb_coord]
    rw [sum_wTajima_eq hn, sum_wFayWu_eq hn]
    simp only [wTajima, wFayWu, Nat.cast_zero, zero_add, mul_one, one_mul]
    have hval :
        ((n : ℝ) - 1) * Δ / ((n : ℝ) * ((n : ℝ) - 1) / 2) -
        Δ / ((n : ℝ) * ((n : ℝ) - 1) / 2) =
        (2 * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) * Δ := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]
      ring
    rw [hval]
    have hnum_pos : 0 < 2 * ((n : ℝ) - 2) := by linarith
    have hden_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos hn_pos hn1_pos
    exact mul_pos (div_pos hnum_pos hden_pos) hΔ
  exact ⟨⟨hFay_hi, hZeng_hi⟩, ⟨hZeng_lo, hFay_lo⟩⟩

end PerturbationAndSeparation

section SweepFinderCLR

noncomputable def klDiv {α : Type*} [Fintype α] (p q : Law α) : ℝ :=
  ∑ x : α, p.mass x * Real.log (p.mass x / q.mass x)

private theorem kl_term_ge_diff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have hflip : Real.log (a / b) = -Real.log (b / a) := by
    rw [← Real.log_inv, inv_div]
  rw [hflip]
  have hmul := mul_le_mul_of_nonneg_left hlog ha.le
  have hba : a * (b / a - 1) = b - a := by
    field_simp [ne_of_gt ha]
  linarith

private theorem kl_term_gt_diff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    a - b < a * Real.log (a / b) := by
  have hne1 : b / a ≠ 1 := by
    intro h
    apply hne
    have := (div_eq_one_iff_eq (ne_of_gt ha)).mp h
    exact this.symm
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hb ha) hne1
  have hflip : Real.log (a / b) = -Real.log (b / a) := by
    rw [← Real.log_inv, inv_div]
  rw [hflip]
  have hmul := mul_lt_mul_of_pos_left hlog ha
  have hba : a * (b / a - 1) = b - a := by
    field_simp [ne_of_gt ha]
  linarith

theorem klDiv_nonneg {α : Type*} [Fintype α] (p q : Law α)
    (hp : ∀ x, 0 < p.mass x) (hq : ∀ x, 0 < q.mass x) :
    0 ≤ klDiv p q := by
  unfold klDiv
  have hsum : ∑ x : α, (p.mass x - q.mass x) = 0 := by
    rw [Finset.sum_sub_distrib, p.total, q.total, sub_self]
  rw [← hsum]
  exact Finset.sum_le_sum fun x _ => kl_term_ge_diff (hp x) (hq x)

theorem klDiv_pos_of_ne {α : Type*} [Fintype α] (p q : Law α)
    (hp : ∀ x, 0 < p.mass x) (hq : ∀ x, 0 < q.mass x) (hne : p ≠ q) :
    0 < klDiv p q := by
  have hex : ∃ x₀ : α, p.mass x₀ ≠ q.mass x₀ := by
    by_contra h
    push Not at h
    exact hne (law_ext h)
  rcases hex with ⟨x₀, hx₀⟩
  unfold klDiv
  have hsum : ∑ x : α, (p.mass x - q.mass x) = 0 := by
    rw [Finset.sum_sub_distrib, p.total, q.total, sub_self]
  rw [← hsum]
  exact Finset.sum_lt_sum (fun x _ => kl_term_ge_diff (hp x) (hq x))
    ⟨x₀, Finset.mem_univ x₀, kl_term_gt_diff (hp x₀) (hq x₀) hx₀⟩

noncomputable def sweepFinderCLR {L : ℕ} {α : Type*} [Fintype α]
    (pSweep pBg : Fin L → Law α) (x : Fin L → α) : ℝ :=
  2 * ∑ ℓ : Fin L, Real.log ((pSweep ℓ).mass (x ℓ) / (pBg ℓ).mass (x ℓ))

noncomputable def expectedSweepFinderCLR {L : ℕ} {α : Type*} [Fintype α]
    (pSweep pBg : Fin L → Law α) : ℝ :=
  ∑ ℓ : Fin L,
    rejection (pSweep ℓ) (fun s => 2 * Real.log ((pSweep ℓ).mass s / (pBg ℓ).mass s))

theorem expectedSweepFinderCLR_eq_two_sum_kl {L : ℕ} {α : Type*} [Fintype α]
    (pSweep pBg : Fin L → Law α) :
    expectedSweepFinderCLR pSweep pBg = 2 * ∑ ℓ : Fin L, klDiv (pSweep ℓ) (pBg ℓ) := by
  unfold expectedSweepFinderCLR rejection klDiv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

theorem expectedSweepFinderCLR_nonneg {L : ℕ} {α : Type*} [Fintype α]
    (pSweep pBg : Fin L → Law α)
    (hp : ∀ ℓ s, 0 < (pSweep ℓ).mass s) (hq : ∀ ℓ s, 0 < (pBg ℓ).mass s) :
    0 ≤ expectedSweepFinderCLR pSweep pBg := by
  rw [expectedSweepFinderCLR_eq_two_sum_kl]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun ℓ _ => klDiv_nonneg _ _ (hp ℓ) (hq ℓ))

theorem expectedSweepFinderCLR_pos_of_exists_ne {L : ℕ} {α : Type*} [Fintype α]
    (pSweep pBg : Fin L → Law α)
    (hp : ∀ ℓ s, 0 < (pSweep ℓ).mass s) (hq : ∀ ℓ s, 0 < (pBg ℓ).mass s)
    (hne : ∃ ℓ : Fin L, pSweep ℓ ≠ pBg ℓ) :
    0 < expectedSweepFinderCLR pSweep pBg := by
  rcases hne with ⟨ℓ₀, hℓ₀⟩
  rw [expectedSweepFinderCLR_eq_two_sum_kl]
  refine mul_pos (by norm_num) ?_
  exact Finset.sum_pos' (fun ℓ _ => klDiv_nonneg _ _ (hp ℓ) (hq ℓ))
    ⟨ℓ₀, Finset.mem_univ ℓ₀, klDiv_pos_of_ne _ _ (hp ℓ₀) (hq ℓ₀) hℓ₀⟩

theorem clr_inflates_by_M_under_complete_linkage {α : Type*} [Fintype α]
    (M : ℕ) (p q : Law α) (s₀ : α) :
    sweepFinderCLR (fun _ : Fin M => p) (fun _ : Fin M => q) (fun _ : Fin M => s₀) =
      (M : ℝ) * (2 * Real.log (p.mass s₀ / q.mass s₀)) := by
  unfold sweepFinderCLR
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end SweepFinderCLR

section StrideThinnedClrRescue

noncomputable def siteLikelihoodRatio {α : Type*} [Fintype α]
    (pSweep pBg : Law α) (s : α) : ℝ :=
  pSweep.mass s / pBg.mass s

theorem siteLikelihoodRatio_nonneg {α : Type*} [Fintype α]
    (pSweep pBg : Law α) (s : α) :
    0 ≤ siteLikelihoodRatio pSweep pBg s :=
  div_nonneg (pSweep.nonneg s) (pBg.nonneg s)

theorem rejection_siteLikelihoodRatio_eq_one {α : Type*} [Fintype α]
    (pSweep pBg : Law α) (hbg : ∀ s : α, 0 < pBg.mass s) :
    rejection pBg (siteLikelihoodRatio pSweep pBg) = 1 := by
  unfold rejection siteLikelihoodRatio
  have hterm : ∀ s : α, pBg.mass s * (pSweep.mass s / pBg.mass s) = pSweep.mass s := by
    intro s
    exact mul_div_cancel₀ (pSweep.mass s) (ne_of_gt (hbg s))
  simp_rw [hterm]
  exact pSweep.total

theorem clr_stride_thinned_evalue_valid {α : Type*} [Fintype α]
    {m K_eff : ℕ} (hm : 0 < m)
    (ρ Δx : ℝ) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx)
    (pBg : Law α) (hbg : ∀ s : α, 0 < pBg.mass s)
    (pSweep : Fin (m * K_eff) → Law α)
    {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ (i : Fin (m * K_eff)) (s : α),
      siteLikelihoodRatio (pSweep i) pBg s ≤ M) :
    let P := markovPathLaw pBg (renewalResetKernel ρ Δx hρ hΔ pBg) (m * K_eff)
    let β := Real.exp (-ρ * (m : ℝ) * Δx)
    let E : Fin (m * K_eff) → α → ℝ := fun i s => siteLikelihoodRatio (pSweep i) pBg s
    (∀ x, 0 ≤ betaMixingStrideEValue m K_eff M β E x) ∧
    rejection P (betaMixingStrideEValue m K_eff M β E) ≤ 1 ∧
    ∀ {γ : ℝ}, 0 < γ →
      probability P (fun x => 1 / γ ≤ betaMixingStrideEValue m K_eff M β E x) ≤ γ := by
  exact renewalReset_stride_evalue_sound hm ρ Δx hρ hΔ pBg hM
    (fun i s => siteLikelihoodRatio (pSweep i) pBg s)
    (fun i s => ⟨siteLikelihoodRatio_nonneg (pSweep i) pBg s, hBound i s⟩)
    (fun i => le_of_eq (rejection_siteLikelihoodRatio_eq_one (pSweep i) pBg hbg))

def evalStrideClrEValueRat (beta M : ℚ) (hMb : 0 ≤ M * beta)
    (subchains : List (List ℚ)) (hm : subchains ≠ []) : RatInterval :=
  let den : RatInterval := ⟨1, 1 + M * beta, by linarith⟩
  let prodChain : List ℚ → RatInterval := fun chain =>
    RatInterval.prodList (chain.map fun e => (RatInterval.point e).divPos den (by norm_num))
  evalUniformAvgRat subchains.length (List.length_pos_iff.mpr hm) (subchains.map prodChain)

theorem evalStrideClrEValueRat_mem {α : Type*} {m K_eff : ℕ} (hm : 0 < m)
    (beta M : ℚ) (hM : 0 ≤ M) (hbeta : 0 ≤ beta)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβle : β ≤ (beta : ℝ))
    (E : Fin (m * K_eff) → α → ℝ) (x : Fin (m * K_eff) → α)
    (eRat : Fin m → Fin K_eff → ℚ)
    (hE : ∀ (r : Fin m) (b : Fin K_eff),
      (eRat r b : ℝ) = E (strideIdx r b) (x (strideIdx r b))) :
    let subchains : List (List ℚ) := List.ofFn fun r : Fin m => List.ofFn fun b : Fin K_eff =>
      eRat r b
    have hne : subchains ≠ [] := by
      intro h
      have hlen : subchains.length = m := List.length_ofFn
      rw [h] at hlen
      simp at hlen
      omega
    (evalStrideClrEValueRat beta M (mul_nonneg hM hbeta) subchains hne).containsReal
      (betaMixingStrideEValue m K_eff (M : ℝ) β E x) := by
  intro subchains hne
  have hlen : subchains.length = m := List.length_ofFn
  let den : RatInterval := ⟨1, 1 + M * beta, by linarith [mul_nonneg hM hbeta]⟩
  have hden_mem : den.containsReal (1 + (M : ℝ) * β) := by
    have hMr : (0 : ℝ) ≤ (M : ℝ) := Rat.cast_nonneg.mpr hM
    constructor
    · simp only [den, Rat.cast_one]
      nlinarith
    · simp only [den, Rat.cast_add, Rat.cast_one, Rat.cast_mul]
      nlinarith
  let prodChain : List ℚ → RatInterval := fun chain =>
    RatInterval.prodList (chain.map fun e => (RatInterval.point e).divPos den (by norm_num))
  have hchain : ∀ r : Fin m,
      (prodChain (List.ofFn fun b : Fin K_eff => eRat r b)).containsReal
        (∏ b : Fin K_eff, E (strideIdx r b) (x (strideIdx r b)) / (1 + (M : ℝ) * β)) := by
    intro r
    dsimp only [prodChain]
    rw [List.map_ofFn]
    refine RatInterval.prodList_ofFn_mem
      (fun b => (RatInterval.point (eRat r b)).divPos den (by norm_num))
      (fun b => E (strideIdx r b) (x (strideIdx r b)) / (1 + (M : ℝ) * β))
      (fun b => ?_)
    rw [← hE r b]
    exact RatInterval.divPos_mem (by norm_num) (RatInterval.point_mem (eRat r b)) hden_mem
  have havg := evalUniformAvgRat_ofFn_mem hm
    (fun r : Fin m => prodChain (List.ofFn fun b : Fin K_eff => eRat r b))
    (fun r : Fin m =>
      ∏ b : Fin K_eff, E (strideIdx r b) (x (strideIdx r b)) / (1 + (M : ℝ) * β))
    hchain
  have hmap :
      subchains.map prodChain =
      List.ofFn (fun r : Fin m => prodChain (List.ofFn fun b : Fin K_eff => eRat r b)) := by
    dsimp only [subchains]
    rw [List.map_ofFn]
    rfl
  have hEq :
      evalStrideClrEValueRat beta M (mul_nonneg hM hbeta) subchains hne =
      evalUniformAvgRat m hm
        (List.ofFn fun r : Fin m => prodChain (List.ofFn fun b : Fin K_eff => eRat r b)) := by
    unfold evalStrideClrEValueRat
    dsimp only
    rw [hmap]
    simp only [evalUniformAvgRat, hlen]
  rw [hEq]
  exact havg

theorem evalStrideClrEValueRat_mem_renewalReset {α : Type*} [Fintype α] {m K_eff : ℕ} (hm : 0 < m)
    (ρ Δx : ℝ) (beta M : ℚ) (hM : 0 ≤ M) (hbeta : 0 ≤ beta)
    (hβle : Real.exp (-ρ * (m : ℝ) * Δx) ≤ (beta : ℝ))
    (pSweep : Fin (m * K_eff) → Law α) (pBg : Law α) (x : Fin (m * K_eff) → α)
    (eRat : Fin m → Fin K_eff → ℚ)
    (hE : ∀ (r : Fin m) (b : Fin K_eff),
      (eRat r b : ℝ) = siteLikelihoodRatio (pSweep (strideIdx r b)) pBg (x (strideIdx r b))) :
    let subchains : List (List ℚ) := List.ofFn fun r : Fin m => List.ofFn fun b : Fin K_eff =>
      eRat r b
    have hne : subchains ≠ [] := by
      intro h
      have hlen : subchains.length = m := List.length_ofFn
      rw [h] at hlen
      simp at hlen
      omega
    (evalStrideClrEValueRat beta M (mul_nonneg hM hbeta) subchains hne).containsReal
      (betaMixingStrideEValue m K_eff (M : ℝ) (Real.exp (-ρ * (m : ℝ) * Δx))
        (fun i s => siteLikelihoodRatio (pSweep i) pBg s) x) :=
  evalStrideClrEValueRat_mem hm beta M hM hbeta (Real.exp_pos _).le hβle
    (fun i s => siteLikelihoodRatio (pSweep i) pBg s) x eRat hE

theorem evalStrideClrEValueRat_mem_smcPrime {α : Type*} [Fintype α] {m K_eff : ℕ} (hm : 0 < m)
    (ρ Δx : ℝ) (beta M : ℚ) (hM : 0 ≤ M) (hbeta : 0 ≤ beta)
    (hβle : Real.exp (-ρ * (m : ℝ) * Δx) ≤ (beta : ℝ))
    (pSweep : Fin (m * K_eff) → Law α) (pBg : Law α) (x : Fin (m * K_eff) → α)
    (eRat : Fin m → Fin K_eff → ℚ)
    (hE : ∀ (r : Fin m) (b : Fin K_eff),
      (eRat r b : ℝ) = siteLikelihoodRatio (pSweep (strideIdx r b)) pBg (x (strideIdx r b))) :
    let subchains : List (List ℚ) := List.ofFn fun r : Fin m => List.ofFn fun b : Fin K_eff =>
      eRat r b
    have hne : subchains ≠ [] := by
      intro h
      have hlen : subchains.length = m := List.length_ofFn
      rw [h] at hlen
      simp at hlen
      omega
    (evalStrideClrEValueRat beta M (mul_nonneg hM hbeta) subchains hne).containsReal
      (betaMixingStrideEValue m K_eff (M : ℝ) (Real.exp (-ρ * (m : ℝ) * Δx))
        (fun i s => siteLikelihoodRatio (pSweep i) pBg s) x) :=
  evalStrideClrEValueRat_mem_renewalReset hm ρ Δx beta M hM hbeta hβle pSweep pBg x eRat hE

theorem clr_stride_computable_ball_confidence_set_sound {S : Type*} [Fintype S] {m K_eff : ℕ}
    (hm : 0 < m)
    (ρ Δx : ℝ) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx)
    (beta M : ℚ) (hM : 0 ≤ M) (hbeta : 0 ≤ beta)
    (hβle : Real.exp (-ρ * (m : ℝ) * Δx) ≤ (beta : ℝ))
    (pBg : Law S) (hbg : ∀ s : S, 0 < pBg.mass s)
    (pSweep : Fin (m * K_eff) → Law S)
    (hBound : ∀ (i : Fin (m * K_eff)) (s : S),
      siteLikelihoodRatio (pSweep i) pBg s ≤ (M : ℝ))
    (eRat : Fin (m * K_eff) → S → ℚ)
    (heRat : ∀ (i : Fin (m * K_eff)) (s : S),
      (eRat i s : ℝ) = siteLikelihoodRatio (pSweep i) pBg s)
    (P : Law (Fin (m * K_eff) → S)) {α δ : ℚ} (hα : 0 ≤ α)
    (hTV : totalVariation P (markovPathLaw pBg (renewalResetKernel ρ Δx hρ hΔ pBg) (m * K_eff)) ≤
      (δ : ℝ)) :
    let B : (Fin (m * K_eff) → S) → RatInterval := fun x =>
      evalStrideClrEValueRat beta M (mul_nonneg hM hbeta)
        (List.ofFn fun r : Fin m =>
          List.ofFn fun b : Fin K_eff => eRat (strideIdx r b) (x (strideIdx r b)))
        (by
          intro h
          have hlen := congrArg List.length h
          simp at hlen
          omega)
    1 - (α : ℝ) ≤ probability P (fun x => decideConfidenceSetMembershipRat α δ (B x) = true) ∧
    probability P (fun x => decideConfidenceSetRejectionRat α δ (B x) = true) ≤ (α : ℝ) := by
  intro B
  have hvalid := clr_stride_thinned_evalue_valid hm ρ Δx hρ hΔ pBg hbg pSweep
    (Rat.cast_nonneg.mpr hM) hBound
  exact computable_ball_confidence_set_sound
    (fun (_ : Unit) x => betaMixingStrideEValue m K_eff (M : ℝ) (Real.exp (-ρ * (m : ℝ) * Δx))
      (fun i s => siteLikelihoodRatio (pSweep i) pBg s) x)
    (fun (_ : Unit) x => B x)
    P (markovPathLaw pBg (renewalResetKernel ρ Δx hρ hΔ pBg) (m * K_eff))
    (θ := ())
    (fun x => evalStrideClrEValueRat_mem_renewalReset hm ρ Δx beta M hM hbeta hβle pSweep pBg x
      (fun r b => eRat (strideIdx r b) (x (strideIdx r b)))
      (fun r b => heRat (strideIdx r b) (x (strideIdx r b))))
    hvalid.1 hvalid.2.1 hα hTV

def kingmanSfsBgRat : Fin 3 → ℚ
  | ⟨0, _⟩ => 6 / 11
  | ⟨1, _⟩ => 3 / 11
  | ⟨2, _⟩ => 2 / 11

def sweepSfsAltRat : Fin 3 → ℚ
  | ⟨0, _⟩ => 4 / 11
  | ⟨1, _⟩ => 1 / 11
  | ⟨2, _⟩ => 6 / 11

def siteLrRat {α : Type*} (pSweep pBg : α → ℚ) (s : α) : ℚ :=
  pSweep s / pBg s

theorem kingmanSfsBgRat_valid :
    (∀ s : Fin 3, 0 < kingmanSfsBgRat s) ∧ ∑ s : Fin 3, kingmanSfsBgRat s = 1 := by
  refine ⟨fun s => ?_, ?_⟩
  · fin_cases s <;> norm_num [kingmanSfsBgRat]
  · rw [Fin.sum_univ_three]
    norm_num [kingmanSfsBgRat]

theorem sweepSfsAltRat_valid :
    (∀ s : Fin 3, 0 < sweepSfsAltRat s) ∧ ∑ s : Fin 3, sweepSfsAltRat s = 1 := by
  refine ⟨fun s => ?_, ?_⟩
  · fin_cases s <;> norm_num [sweepSfsAltRat]
  · rw [Fin.sum_univ_three]
    norm_num [sweepSfsAltRat]

theorem witness_siteLrRat_le_three :
    ∀ s : Fin 3, siteLrRat sweepSfsAltRat kingmanSfsBgRat s ≤ 3 := by
  intro s
  fin_cases s <;> norm_num [siteLrRat, sweepSfsAltRat, kingmanSfsBgRat]

theorem witness_clr_stride_evalue_rejects :
    decideConfidenceSetRejectionRat (1 / 20) (1 / 100)
      (evalStrideClrEValueRat (1 / 100) 3 (by norm_num)
        [ ([2, 2, 2, 0, 2] : List (Fin 3)).map (siteLrRat sweepSfsAltRat kingmanSfsBgRat),
          ([2, 2, 1, 2, 2] : List (Fin 3)).map (siteLrRat sweepSfsAltRat kingmanSfsBgRat) ]
        (by decide)) = true := by
  decide +kernel

end StrideThinnedClrRescue

end Rhone.Statistics.SelectionScans.SfsNeutrality
