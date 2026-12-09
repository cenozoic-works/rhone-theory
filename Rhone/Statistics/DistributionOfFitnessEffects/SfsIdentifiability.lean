/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Rhone.Statistics.Identifiability.GenicSfs.FiveSfsExplicitEpoch
public import Rhone.Statistics.Identifiability.GenicSfs.FourSfsFolded
public import Rhone.Statistics.Identifiability.GenicSfs.ThreeSfsOverlap
public import Rhone.Statistics.Identifiability.NeutralEpochs.MeanSfsGeometry

/-! # Unfolded and folded SFS, DFE identifiability, and shared-history contrasts -/

@[expose] public section

namespace Rhone.Statistics.DistributionOfFitnessEffects

open Coalescent Filter Finset MeasureTheory Rhone.Statistics Rhone.Statistics.Identifiability Set
open scoped Interval NNReal Topology

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
noncomputable def foldedPrfWeight (a x : ℝ) : ℝ :=
  if a = 0 then 1
  else (2 - Real.exp (-a * (1 - x)) - Real.exp (-a * x)) / (1 - Real.exp (-a))

private noncomputable def prfKernelWeight (a x : ℝ) : ℝ :=
  if a = 0 then 1 - x else (1 - Real.exp (-a * (1 - x))) / (1 - Real.exp (-a))

private theorem continuous_prfKernelWeight (a : ℝ) : Continuous (prfKernelWeight a) := by
  unfold prfKernelWeight
  split_ifs <;> fun_prop

private theorem prfKernelWeight_add_symm (a x : ℝ) :
    prfKernelWeight a x + prfKernelWeight a (1 - x) = foldedPrfWeight a x := by
  unfold prfKernelWeight foldedPrfWeight
  by_cases ha : a = 0
  · simp [ha]
  · simp only [ha, ↓reduceIte, sub_sub_cancel]
    ring

private theorem one_sub_exp_ne_zero {x : ℝ} (hx : x ≠ 0) : 1 - Real.exp x ≠ 0 := by
  intro h
  have h1 : Real.exp x = 1 := by linarith
  exact hx (Real.exp_injective (h1.trans Real.exp_zero.symm))

private theorem exp_sub_one_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.exp x - 1 ≠ 0 := by
  intro h
  have h1 : Real.exp x = 1 := by linarith
  exact hx (Real.exp_injective (h1.trans Real.exp_zero.symm))

private theorem foldedPrfWeight_add_neg (a x : ℝ) :
    foldedPrfWeight a x + foldedPrfWeight (-a) x = 2 * foldedPrfWeight 0 x := by
  unfold foldedPrfWeight
  by_cases ha : a = 0
  · simp [ha]
    norm_num
  · have hna : -a ≠ 0 := neg_ne_zero.mpr ha
    simp only [ha, hna, ↓reduceIte, neg_neg, mul_one]
    have hd₁ : 1 - Real.exp (-a) ≠ 0 := one_sub_exp_ne_zero hna
    have hd₂ : 1 - Real.exp a ≠ 0 := one_sub_exp_ne_zero ha
    have hmul : Real.exp (-a) * Real.exp a = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp1 : Real.exp (-a) * Real.exp (a * (1 - x)) = Real.exp (-a * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp2 : Real.exp (-a) * Real.exp (a * x) = Real.exp (-a * (1 - x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hneg_eq :
        (2 - Real.exp (a * (1 - x)) - Real.exp (a * x)) / (1 - Real.exp a) =
          (Real.exp (-a * (1 - x)) + Real.exp (-a * x) - 2 * Real.exp (-a)) /
            (1 - Real.exp (-a)) := by
      rw [div_eq_div_iff hd₂ hd₁]
      have h1 : Real.exp (-a) * (1 - Real.exp a) = -(1 - Real.exp (-a)) := by
        rw [mul_sub, mul_one, hmul]
        ring
      have h2 :
          Real.exp (-a) * (2 - Real.exp (a * (1 - x)) - Real.exp (a * x)) =
            -(Real.exp (-a * (1 - x)) + Real.exp (-a * x) - 2 * Real.exp (-a)) := by
        rw [mul_sub, mul_sub, hexp1, hexp2]
        ring
      have hePos : Real.exp (-a) ≠ 0 := (Real.exp_pos _).ne'
      apply mul_left_cancel₀ hePos
      calc
        Real.exp (-a) * ((2 - Real.exp (a * (1 - x)) - Real.exp (a * x)) * (1 - Real.exp (-a)))
            = (Real.exp (-a) * (2 - Real.exp (a * (1 - x)) - Real.exp (a * x))) *
                (1 - Real.exp (-a)) := by ring
        _ = (Real.exp (-a * (1 - x)) + Real.exp (-a * x) - 2 * Real.exp (-a)) *
              (Real.exp (-a) * (1 - Real.exp a)) := by rw [h1, h2]; ring
        _ = Real.exp (-a) *
              ((Real.exp (-a * (1 - x)) + Real.exp (-a * x) - 2 * Real.exp (-a)) *
                (1 - Real.exp a)) := by ring
    rw [hneg_eq, ← add_div]
    have hnum :
        2 - Real.exp (-a * (1 - x)) - Real.exp (-a * x) +
            (Real.exp (-a * (1 - x)) + Real.exp (-a * x) - 2 * Real.exp (-a)) =
          2 * (1 - Real.exp (-a)) := by ring
    rw [hnum, mul_div_cancel_right₀ _ hd₁]

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrfBin_folded_kernel_identity (a : ℝ) {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    genicPrfBin a n i + genicPrfBin a n (n - i) =
      (n.choose i : ℝ) *
        ∫ x in (0 : ℝ)..1, x ^ (i - 1) * (1 - x) ^ (n - i - 1) * foldedPrfWeight a x := by
  have _ := hi
  have hchoose : n.choose (n - i) = n.choose i := Nat.choose_symm hin.le
  have hsub : n - (n - i) = i := Nat.sub_sub_self hin.le
  have h1 :
      genicPrfBin a n i =
        (n.choose i : ℝ) *
          ∫ x in (0 : ℝ)..1, x ^ (i - 1) * (1 - x) ^ (n - i - 1) * prfKernelWeight a x := by
    rfl
  have h2 :
      genicPrfBin a n (n - i) =
        (n.choose i : ℝ) *
          ∫ x in (0 : ℝ)..1, x ^ (i - 1) * (1 - x) ^ (n - i - 1) *
            prfKernelWeight a (1 - x) := by
    unfold genicPrfBin
    rw [hchoose, hsub]
    congr 1
    let g : ℝ → ℝ := fun x => x ^ (n - i - 1) * (1 - x) ^ (i - 1) * prfKernelWeight a x
    have hcomp : (∫ x in (0 : ℝ)..1, g (1 - x)) = ∫ x in (0 : ℝ)..1, g x := by
      rw [intervalIntegral.integral_comp_sub_left]
      norm_num
    change (∫ x in (0 : ℝ)..1, g x) = _
    rw [← hcomp]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [g, sub_sub_cancel]
    ring
  have hc1 :
      Continuous (fun x : ℝ => x ^ (i - 1) * (1 - x) ^ (n - i - 1) * prfKernelWeight a x) := by
    exact ((continuous_id.pow _).mul ((continuous_const.sub continuous_id).pow _)).mul
      (continuous_prfKernelWeight a)
  have hc2 :
      Continuous (fun x : ℝ => x ^ (i - 1) * (1 - x) ^ (n - i - 1) *
        prfKernelWeight a (1 - x)) := by
    exact ((continuous_id.pow _).mul ((continuous_const.sub continuous_id).pow _)).mul
      ((continuous_prfKernelWeight a).comp (continuous_const.sub continuous_id))
  rw [h1, h2, ← mul_add,
    ← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [← mul_add, prfKernelWeight_add_symm]

theorem genicPrfBin_folded_add_neg (a : ℝ) {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    (genicPrfBin a n i + genicPrfBin a n (n - i)) +
        (genicPrfBin (-a) n i + genicPrfBin (-a) n (n - i)) =
      2 * (genicPrfBin 0 n i + genicPrfBin 0 n (n - i)) := by
  rw [genicPrfBin_folded_kernel_identity a hi hin,
    genicPrfBin_folded_kernel_identity (-a) hi hin,
    genicPrfBin_folded_kernel_identity 0 hi hin]
  have hc (b : ℝ) :
      Continuous (fun x : ℝ => x ^ (i - 1) * (1 - x) ^ (n - i - 1) * foldedPrfWeight b x) := by
    unfold foldedPrfWeight
    split_ifs <;> fun_prop
  rw [← mul_add, ← intervalIntegral.integral_add ((hc a).intervalIntegrable _ _)
    ((hc (-a)).intervalIntegrable _ _)]
  have hfun :
      (fun x : ℝ =>
        x ^ (i - 1) * (1 - x) ^ (n - i - 1) * foldedPrfWeight a x +
          x ^ (i - 1) * (1 - x) ^ (n - i - 1) * foldedPrfWeight (-a) x) =
      fun x => 2 * (x ^ (i - 1) * (1 - x) ^ (n - i - 1) * foldedPrfWeight 0 x) := by
    funext x
    rw [← mul_add, foldedPrfWeight_add_neg]
    ring
  rw [hfun, intervalIntegral.integral_const_mul]
  ring

private theorem integrable_piecewise_one {K : ℕ} {c s : ℕ → ℝ} (h : IsEpochSchedule K c s) :
    IntegrableOn (fun t => Real.exp (-cumIntensity (piecewiseSize K c s) t)) (Ioi 0) := by
  simpa only [one_mul] using
    (integral_exp_neg_cumIntensity_piecewiseSize h (one_pos : (0 : ℝ) < 1)).1

private theorem genicPrfBin_delete_one (a : ℝ) {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    ((n + 1 : ℕ) : ℝ) * genicPrfBin a n i =
      ((n + 1 - i : ℕ) : ℝ) * genicPrfBin a (n + 1) i +
        ((i + 1 : ℕ) : ℝ) * genicPrfBin a (n + 1) (i + 1) := by
  let k : Fin (n + 1) := ⟨i, by omega⟩
  have h1 := downsampleSpectrum_delete_one (genicPrfBin a (n + 1)) k hin
  rw [downsampleSpectrum_genicPrfBin a (Nat.le_succ n) (by exact hi) hin] at h1
  exact h1

theorem genicPrf_folded_matched_n4 (a : ℝ) :
    ∃ (K : ℕ) (c s : ℕ → ℝ), IsEpochSchedule K c s ∧
      ∀ i, 1 ≤ i → i < 4 →
        (∫ x, markedKingmanSfs 4 i x ∂variableSizeMarkedLaw 4 (piecewiseSize K c s) 1) +
          (∫ x, markedKingmanSfs 4 (4 - i) x ∂variableSizeMarkedLaw 4 (piecewiseSize K c s) 1) =
          genicPrfBin a 4 i + genicPrfBin a 4 (4 - i) := by
  obtain ⟨K, c, s, hs, h13, h2⟩ := genicPrf_four_folded_epoch_matches a
  refine ⟨K, c, s, hs, fun i hi hin => ?_⟩
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl
  · exact h13
  · norm_num only [Nat.reduceSub]
    linarith [h2]
  · norm_num only [Nat.reduceSub]
    linarith [h13]

theorem genicPrf_folded_matched_n3 (a : ℝ) :
    ∃ (K : ℕ) (c s : ℕ → ℝ), IsEpochSchedule K c s ∧
      ∀ i, 1 ≤ i → i < 3 →
        (∫ x, markedKingmanSfs 3 i x ∂variableSizeMarkedLaw 3 (piecewiseSize K c s) 1) +
          (∫ x, markedKingmanSfs 3 (3 - i) x ∂variableSizeMarkedLaw 3 (piecewiseSize K c s) 1) =
          genicPrfBin a 3 i + genicPrfBin a 3 (3 - i) := by
  obtain ⟨K, c, s, hs, h13, h2⟩ := genicPrf_four_folded_epoch_matches a
  have hν := isSizeFunction_piecewiseSize hs
  have hI := integrable_piecewise_one hs
  have hm1 := variableSizeMarkedLaw_sfs_delete_one hν hI (n := 3) (i := 1) (by decide) (by decide) 1
  have hm2 := variableSizeMarkedLaw_sfs_delete_one hν hI (n := 3) (i := 2) (by decide) (by decide) 1
  have hg1 := genicPrfBin_delete_one a (n := 3) (i := 1) (by decide) (by decide)
  have hg2 := genicPrfBin_delete_one a (n := 3) (i := 2) (by decide) (by decide)
  norm_num at hm1 hm2 hg1 hg2
  refine ⟨K, c, s, hs, fun i hi hin => ?_⟩
  rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
  · norm_num only [Nat.reduceSub]
    linarith
  · norm_num only [Nat.reduceSub]
    linarith

theorem genicPrf_folded_matched_n2 (a : ℝ) :
    ∃ (K : ℕ) (c s : ℕ → ℝ), IsEpochSchedule K c s ∧
      ∀ i, 1 ≤ i → i < 2 →
        (∫ x, markedKingmanSfs 2 i x ∂variableSizeMarkedLaw 2 (piecewiseSize K c s) 1) +
          (∫ x, markedKingmanSfs 2 (2 - i) x ∂variableSizeMarkedLaw 2 (piecewiseSize K c s) 1) =
          genicPrfBin a 2 i + genicPrfBin a 2 (2 - i) := by
  obtain ⟨K, c, s, hs, h3⟩ := genicPrf_folded_matched_n3 a
  have h31 := h3 1 (by decide) (by decide)
  norm_num only [Nat.reduceSub] at h31
  have hν := isSizeFunction_piecewiseSize hs
  have hI := integrable_piecewise_one hs
  have hm := variableSizeMarkedLaw_sfs_delete_one hν hI (n := 2) (i := 1) (by decide) (by decide) 1
  have hg := genicPrfBin_delete_one a (n := 2) (i := 1) (by decide) (by decide)
  norm_num at hm hg
  refine ⟨K, c, s, hs, fun i hi hin => ?_⟩
  obtain rfl : i = 1 := by omega
  norm_num only [Nat.reduceSub]
  linarith

theorem genicPrf_folded_matched_n5 (a : ℝ) :
    ∃ (K : ℕ) (c s : ℕ → ℝ), IsEpochSchedule K c s ∧
      ∀ i, 1 ≤ i → i < 5 →
        (∫ x, markedKingmanSfs 5 i x ∂variableSizeMarkedLaw 5 (piecewiseSize K c s) 1) +
          (∫ x, markedKingmanSfs 5 (5 - i) x ∂variableSizeMarkedLaw 5 (piecewiseSize K c s) 1) =
          genicPrfBin a 5 i + genicPrfBin a 5 (5 - i) := by
  obtain ⟨K, c, s, hs, h13, h2⟩ := genicPrf_four_folded_epoch_matches a
  have hν := isSizeFunction_piecewiseSize hs
  have hI := integrable_piecewise_one hs
  have hm1 := variableSizeMarkedLaw_sfs_delete_one hν hI (n := 4) (i := 1) (by decide) (by decide) 1
  have hm2 := variableSizeMarkedLaw_sfs_delete_one hν hI (n := 4) (i := 2) (by decide) (by decide) 1
  have hm3 := variableSizeMarkedLaw_sfs_delete_one hν hI (n := 4) (i := 3) (by decide) (by decide) 1
  have hg1 := genicPrfBin_delete_one a (n := 4) (i := 1) (by decide) (by decide)
  have hg2 := genicPrfBin_delete_one a (n := 4) (i := 2) (by decide) (by decide)
  have hg3 := genicPrfBin_delete_one a (n := 4) (i := 3) (by decide) (by decide)
  norm_num at hm1 hm2 hm3 hg1 hg2 hg3
  refine ⟨K, c, s, hs, fun i hi hin => ?_⟩
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl
  · norm_num only [Nat.reduceSub]
    linarith
  · norm_num only [Nat.reduceSub]
    linarith
  · norm_num only [Nat.reduceSub]
    linarith
  · norm_num only [Nat.reduceSub]
    linarith

def IsNeutralEpochMatched (n : ℕ) (p : ℕ → ℝ) : Prop :=
  ∃ (K : ℕ) (c s : ℕ → ℝ), IsEpochSchedule K c s ∧
    ∀ i, 1 ≤ i → i < n →
      (∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n (piecewiseSize K c s) 1) = p i

private theorem coe_one_nnreal_ne_zero : ((1 : ℝ≥0) : ℝ) ≠ 0 := by norm_num

private theorem isNeutralEpochMatched_iff_interior {m : ℕ} (p : ℕ → ℝ) :
    IsNeutralEpochMatched (m + 2) p ↔
      0 < (kingmanClockToSfsEquiv (m + 1) ((1 : ℝ≥0) : ℝ) coe_one_nnreal_ne_zero).symm
            (fun i : Fin (m + 1) => p (m + 1 - i.val)) 0 ∧
      (fun i : Fin m =>
        (kingmanClockToSfsEquiv (m + 1) ((1 : ℝ≥0) : ℝ) coe_one_nnreal_ne_zero).symm
          (fun j : Fin (m + 1) => p (m + 1 - j.val)) i.succ /
        (kingmanClockToSfsEquiv (m + 1) ((1 : ℝ≥0) : ℝ) coe_one_nnreal_ne_zero).symm
          (fun j : Fin (m + 1) => p (m + 1 - j.val)) 0) ∈
        interior (convexHull ℝ (neutralMonomialCurve kingmanMomentPower '' Icc 0 1)) := by
  have he := exists_positive_epochs_kingman_mean_sfs_iff (1 : ℝ≥0) coe_one_nnreal_ne_zero
    (fun i : Fin (m + 1) => p (m + 1 - i.val))
  dsimp only at he
  rw [← he]
  unfold IsNeutralEpochMatched
  constructor
  · rintro ⟨K, c, s, hs, hm⟩
    refine ⟨K, c, s, hs, ?_⟩
    funext i
    have hi := i.isLt
    exact hm (m + 1 - i.val) (by omega) (by omega)
  · rintro ⟨K, c, s, hs, hm⟩
    refine ⟨K, c, s, hs, fun i hi hin => ?_⟩
    let j : Fin (m + 1) := ⟨m + 1 - i, by omega⟩
    have hj := congrFun hm j
    have hsub : m + 1 - j.val = i := by dsimp [j]; omega
    simpa only [kingmanMeanSfs, hsub] using hj

private theorem isNeutralEpochMatched_pos_comb {n : ℕ} (hn : 2 ≤ n)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hpos : 0 < α + β)
    {p q : ℕ → ℝ} (hp : IsNeutralEpochMatched n p) (hq : IsNeutralEpochMatched n q) :
    IsNeutralEpochMatched n (fun i => α * p i + β * q i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [isNeutralEpochMatched_iff_interior] at hp hq ⊢
  set L := kingmanClockToSfsEquiv (m + 1) ((1 : ℝ≥0) : ℝ) coe_one_nnreal_ne_zero
  set U := interior (convexHull ℝ (neutralMonomialCurve kingmanMomentPower '' Icc 0 1))
  set sp : Fin (m + 1) → ℝ := fun i => p (m + 1 - i.val)
  set sq : Fin (m + 1) → ℝ := fun i => q (m + 1 - i.val)
  set bp := L.symm sp
  set bq := L.symm sq
  have hcomb : (fun i : Fin (m + 1) => α * p (m + 1 - i.val) + β * q (m + 1 - i.val)) =
      α • sp + β • sq := by
    funext i
    simp [sp, sq]
  have hb : L.symm (α • sp + β • sq) = α • bp + β • bq := by
    rw [map_add, map_smul, map_smul]
  rw [hcomb, hb]
  have hb0 : 0 < (α • bp + β • bq) 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases lt_or_eq_of_le hα with hα' | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos hα' hp.1) (mul_nonneg hβ hq.1.le)
    · have hβ' : 0 < β := by linarith
      simpa using mul_pos hβ' hq.1
  refine ⟨hb0, ?_⟩
  let t₁ : ℝ := α * bp 0 / (α * bp 0 + β * bq 0)
  let t₂ : ℝ := β * bq 0 / (α * bp 0 + β * bq 0)
  have hden : 0 < α * bp 0 + β * bq 0 := by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hb0
  have ht₁ : 0 ≤ t₁ := div_nonneg (mul_nonneg hα hp.1.le) hden.le
  have ht₂ : 0 ≤ t₂ := div_nonneg (mul_nonneg hβ hq.1.le) hden.le
  have ht : t₁ + t₂ = 1 := by
    dsimp [t₁, t₂]
    rw [← add_div, div_self hden.ne']
  have hconv : Convex ℝ U := (convex_convexHull ℝ _).interior
  have hmem := hconv hp.2 hq.2 ht₁ ht₂ ht
  convert hmem using 1
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t₁, t₂]
  have hbp0 : bp 0 ≠ 0 := hp.1.ne'
  have hbq0 : bq 0 ≠ 0 := hq.1.ne'
  field_simp [hden.ne', hbp0, hbq0]

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem isNeutralEpochMatched_convex_cone {n : ℕ} (hn : 2 ≤ n) :
    (∀ {α : ℝ}, 0 < α → ∀ {p : ℕ → ℝ},
      IsNeutralEpochMatched n p → IsNeutralEpochMatched n (fun i => α * p i)) ∧
    (∀ {α β : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → ∀ {p q : ℕ → ℝ},
      IsNeutralEpochMatched n p → IsNeutralEpochMatched n q →
      IsNeutralEpochMatched n (fun i => α * p i + β * q i)) := by
  refine ⟨fun {α} hα {p} hp => ?_, fun {α β} hα hβ h1 {p q} hp hq =>
    isNeutralEpochMatched_pos_comb hn hα hβ (by linarith) hp hq⟩
  simpa using isNeutralEpochMatched_pos_comb hn hα.le le_rfl (by linarith) hp hp

noncomputable def prependUnitEpoch (δ : ℝ) (ν : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < δ then 1 else ν (t - δ)

private theorem intervalIntegrable_prependUnitEpoch {δ : ℝ} (hδ : 0 < δ) {ν : ℝ → ℝ}
    (hν : IsSizeFunction ν) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => (prependUnitEpoch δ ν s)⁻¹) volume 0 t := by
  have hne : ∀ᵐ s ∂volume, s ≠ δ := by
    rw [ae_iff]
    simp
  by_cases htd : t ≤ δ
  · refine (intervalIntegrable_const (c := (1 : ℝ))).congr_ae ?_
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_uIoc] with s hs_ne hs
    rw [uIoc_of_le ht] at hs
    have hlt : s < δ := lt_of_le_of_ne (hs.2.trans htd) hs_ne
    simp [prependUnitEpoch, hlt]
  · push Not at htd
    have hleft : IntervalIntegrable (fun s => (prependUnitEpoch δ ν s)⁻¹) volume 0 δ := by
      refine (intervalIntegrable_const (c := (1 : ℝ))).congr_ae ?_
      filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_uIoc] with s hs_ne hs
      rw [uIoc_of_le hδ.le] at hs
      have hlt : s < δ := lt_of_le_of_ne hs.2 hs_ne
      simp [prependUnitEpoch, hlt]
    have hright : IntervalIntegrable (fun s => (prependUnitEpoch δ ν s)⁻¹) volume δ t := by
      have hshift : IntervalIntegrable (fun s => (ν (s - δ))⁻¹) volume δ t := by
        have hbase := hν.intervalIntegrable (t - δ) (by linarith)
        have hcomp := hbase.comp_sub_right δ
        simpa [sub_self] using hcomp
      refine hshift.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [uIoc_of_le htd.le] at hs
      have hge : ¬ s < δ := not_lt.mpr hs.1.le
      simp [prependUnitEpoch, hge]
    exact hleft.trans hright

private theorem cumIntensity_prependUnitEpoch_of_le {δ : ℝ} {ν : ℝ → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (htd : t ≤ δ) :
    cumIntensity (prependUnitEpoch δ ν) t = t := by
  unfold cumIntensity
  have hcongr :
      (∫ s in (0 : ℝ)..t, (prependUnitEpoch δ ν s)⁻¹) = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ s ∂volume, s ≠ δ := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with s hs_ne hs
    rw [uIoc_of_le ht] at hs
    have hlt : s < δ := lt_of_le_of_ne (hs.2.trans htd) hs_ne
    simp [prependUnitEpoch, hlt]
  rw [hcongr]
  simp

private theorem cumIntensity_prependUnitEpoch_of_ge {δ : ℝ} (hδ : 0 < δ) {ν : ℝ → ℝ}
    (hν : IsSizeFunction ν) {t : ℝ} (htd : δ ≤ t) :
    cumIntensity (prependUnitEpoch δ ν) t = δ + cumIntensity ν (t - δ) := by
  have ht : 0 ≤ t := hδ.le.trans htd
  have h1 := intervalIntegrable_prependUnitEpoch hδ hν hδ.le
  have h2 : IntervalIntegrable (fun s => (prependUnitEpoch δ ν s)⁻¹) volume δ t :=
    (intervalIntegrable_prependUnitEpoch hδ hν hδ.le).symm.trans
      (intervalIntegrable_prependUnitEpoch hδ hν ht)
  unfold cumIntensity
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hleft : (∫ s in (0 : ℝ)..δ, (prependUnitEpoch δ ν s)⁻¹) = δ :=
    cumIntensity_prependUnitEpoch_of_le hδ.le le_rfl
  have hright : (∫ s in δ..t, (prependUnitEpoch δ ν s)⁻¹) = ∫ u in (0 : ℝ)..(t - δ), (ν u)⁻¹ := by
    have hcongr :
        (∫ s in δ..t, (prependUnitEpoch δ ν s)⁻¹) = ∫ s in δ..t, (ν (s - δ))⁻¹ := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with s hs
      rw [uIoc_of_le htd] at hs
      have hge : ¬ s < δ := not_lt.mpr hs.1.le
      simp [prependUnitEpoch, hge]
    rw [hcongr, intervalIntegral.integral_comp_sub_right (fun u => (ν u)⁻¹) δ, sub_self]
  rw [hleft, hright]

theorem isSizeFunction_prependUnitEpoch {δ : ℝ} (hδ : 0 < δ) {ν : ℝ → ℝ}
    (hν : IsSizeFunction ν) : IsSizeFunction (prependUnitEpoch δ ν) where
  pos t ht := by
    unfold prependUnitEpoch
    split_ifs with h
    · norm_num
    · exact hν.pos (t - δ) (by linarith)
  intervalIntegrable t ht := intervalIntegrable_prependUnitEpoch hδ hν ht
  tendsto_atTop := by
    have hshift : Tendsto (fun t : ℝ => δ + cumIntensity ν (t - δ)) atTop atTop := by
      have hsub : Tendsto (fun t : ℝ => t - δ) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-δ) tendsto_id
      exact tendsto_atTop_add_const_left atTop δ (hν.tendsto_atTop.comp hsub)
    refine hshift.congr' ?_
    filter_upwards [eventually_ge_atTop δ] with t ht
    exact (cumIntensity_prependUnitEpoch_of_ge hδ hν ht).symm

private theorem integrableOn_shift_Ioi {δ : ℝ} {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) :
    IntegrableOn (fun t => g (t - δ)) (Ioi δ) := by
  rw [← MeasureTheory.integrable_indicator_iff measurableSet_Ioi] at hg ⊢
  have hcomp : Integrable (fun t : ℝ => (Ioi (0 : ℝ)).indicator g (t - δ)) volume :=
    hg.comp_sub_right δ
  refine hcomp.congr (Eventually.of_forall fun t => ?_)
  by_cases ht : δ < t
  · have h1 : t ∈ Ioi δ := ht
    have h2 : t - δ ∈ Ioi (0 : ℝ) := by change 0 < t - δ; linarith
    simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
  · have h1 : t ∉ Ioi δ := ht
    have h2 : t - δ ∉ Ioi (0 : ℝ) := by change ¬ 0 < t - δ; linarith
    simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

private theorem setIntegral_shift_Ioi (δ : ℝ) (g : ℝ → ℝ) :
    (∫ t in Ioi δ, g (t - δ)) = ∫ u in Ioi 0, g u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_add_right_eq_self ((Ioi δ).indicator (fun t => g (t - δ))) δ]
  congr 1
  funext u
  by_cases hu : 0 < u
  · have h1 : u + δ ∈ Ioi δ := by change δ < u + δ; linarith
    have h2 : u ∈ Ioi (0 : ℝ) := hu
    simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
  · have h1 : u + δ ∉ Ioi δ := by change ¬ δ < u + δ; linarith
    have h2 : u ∉ Ioi (0 : ℝ) := hu
    simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

theorem integrableOn_prependUnitEpoch {δ : ℝ} (hδ : 0 < δ) {ν : ℝ → ℝ}
    (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Ioi 0)) :
    IntegrableOn (fun t => Real.exp (-cumIntensity (prependUnitEpoch δ ν) t)) (Ioi 0) := by
  have hunion : Ioi (0 : ℝ) = Ioc 0 δ ∪ Ioi δ := (Set.Ioc_union_Ioi_eq_Ioi hδ.le).symm
  rw [hunion]
  apply IntegrableOn.union
  · have hbase : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioc 0 δ) :=
      (Continuous.intervalIntegrable (by fun_prop) 0 δ).1
    refine hbase.congr_fun (fun t ht => ?_) measurableSet_Ioc
    rw [cumIntensity_prependUnitEpoch_of_le ht.1.le ht.2]
  · have hbase : IntegrableOn (fun t : ℝ => Real.exp (-δ) * Real.exp (-cumIntensity ν (t - δ)))
        (Ioi δ) := (integrableOn_shift_Ioi (δ := δ) hI).const_mul (Real.exp (-δ))
    refine hbase.congr_fun (fun t ht => ?_) measurableSet_Ioi
    rw [cumIntensity_prependUnitEpoch_of_ge hδ hν ht.le, neg_add, Real.exp_add]

theorem clockLaplace_prependUnitEpoch {δ : ℝ} (hδ : 0 < δ) {ν : ℝ → ℝ}
    (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Ioi 0))
    {r : ℝ} (hr : 1 ≤ r) :
    clockLaplace (prependUnitEpoch δ ν) r =
      (1 - Real.exp (-r * δ)) / r + Real.exp (-r * δ) * clockLaplace ν r := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hν' := isSizeFunction_prependUnitEpoch hδ hν
  have hI' := integrableOn_prependUnitEpoch hδ hν hI
  have hInt := integrableOn_exp_neg_mul_cumIntensity hν' hI' hr
  have hunion : Ioi (0 : ℝ) = Ioc 0 δ ∪ Ioi δ := (Set.Ioc_union_Ioi_eq_Ioi hδ.le).symm
  have hsplit :
      clockLaplace (prependUnitEpoch δ ν) r =
        (∫ t in Ioc 0 δ, Real.exp (-(r * cumIntensity (prependUnitEpoch δ ν) t))) +
          ∫ t in Ioi δ, Real.exp (-(r * cumIntensity (prependUnitEpoch δ ν) t)) := by
    unfold clockLaplace
    rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hInt.mono_set Set.Ioc_subset_Ioi_self)
      (hInt.mono_set (Set.Ioi_subset_Ioi hδ.le))]
  have hleft :
      (∫ t in Ioc 0 δ, Real.exp (-(r * cumIntensity (prependUnitEpoch δ ν) t))) =
        (1 - Real.exp (-r * δ)) / r := by
    have hcongr :
        (∫ t in Ioc 0 δ, Real.exp (-(r * cumIntensity (prependUnitEpoch δ ν) t))) =
          ∫ t in Ioc 0 δ, Real.exp (-r * t) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [cumIntensity_prependUnitEpoch_of_le ht.1.le ht.2, neg_mul]
    rw [hcongr, ← intervalIntegral.integral_of_le hδ.le,
      intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hr0.ne'),
      integral_exp]
    simp only [mul_zero, Real.exp_zero, smul_eq_mul]
    field_simp [hr0.ne']
    ring
  have hright :
      (∫ t in Ioi δ, Real.exp (-(r * cumIntensity (prependUnitEpoch δ ν) t))) =
        Real.exp (-r * δ) * clockLaplace ν r := by
    have hcongr :
        (∫ t in Ioi δ, Real.exp (-(r * cumIntensity (prependUnitEpoch δ ν) t))) =
          ∫ t in Ioi δ, Real.exp (-r * δ) * Real.exp (-(r * cumIntensity ν (t - δ))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [cumIntensity_prependUnitEpoch_of_ge hδ hν ht.le, ← Real.exp_add]
      congr 1
      ring
    rw [hcongr, integral_const_mul]
    congr 1
    exact setIntegral_shift_Ioi δ (fun u => Real.exp (-(r * cumIntensity ν u)))
  rw [hsplit, hleft, hright]

theorem recent_constant_epoch_preserves_matched {δ : ℝ} (hδ : 0 < δ) {ν : ℝ → ℝ}
    (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Ioi 0)) :
    IsSizeFunction (prependUnitEpoch δ ν) ∧
    (∀ {r : ℝ}, 1 ≤ r →
      clockLaplace (prependUnitEpoch δ ν) r =
        (1 - Real.exp (-r * δ)) / r + Real.exp (-r * δ) * clockLaplace ν r) ∧
    (∀ {n : ℕ}, 2 ≤ n →
      IsNeutralEpochMatched n (fun i =>
        ∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n (prependUnitEpoch δ ν) 1)) := by
  have hν' := isSizeFunction_prependUnitEpoch hδ hν
  have hI' := integrableOn_prependUnitEpoch hδ hν hI
  refine ⟨hν', fun hr => clockLaplace_prependUnitEpoch hδ hν hI hr, fun {n} hn => ?_⟩
  obtain ⟨K, c, s, hs, hm⟩ := exists_positive_epochs_exact_neutral_sfs hn hν' hI'
  exact ⟨K, c, s, hs, fun i hi hin => hm 1 hi hin⟩

/-- Source: kingman1982, Thm 3. -/
theorem genicPrf_matched_of_le (a : ℝ) {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hle : n₁ ≤ n₂)
    (h : IsNeutralEpochMatched n₂ (genicPrfBin a n₂)) :
    IsNeutralEpochMatched n₁ (genicPrfBin a n₁) := by
  have _ := hn₁
  obtain ⟨K, c, s, hs, hm⟩ := h
  refine ⟨K, c, s, hs, fun i hi hin => ?_⟩
  have hres := variableSizeMarkedLaw_genicPrf_match_of_le
    (isSizeFunction_piecewiseSize hs) (integrable_piecewise_one hs) hle (1 : ℝ≥0) 1 a
    (fun j hj hjn => by simpa using hm j hj hjn) i hi hin
  simpa using hres

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_four_halfline_and_five_strict_drop :
    (∃ c₄ : ℝ, (743381 / 100000 : ℝ) < c₄ ∧ c₄ < 371691 / 50000 ∧
      ∀ a : ℝ, IsNeutralEpochMatched 4 (genicPrfBin a 4) ↔ a < c₄) ∧
    IsNeutralEpochMatched 4 (genicPrfBin 6 4) ∧
    (∀ n : ℕ, 5 ≤ n → ¬ IsNeutralEpochMatched n (genicPrfBin 6 n)) ∧
    (∀ a : ℝ, |a - 1| ≤ 1 / 100000 → IsNeutralEpochMatched 5 (genicPrfBin a 5)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨c₄, hc₁, hc₂, hiff⟩ := genicPrf_four_epoch_threshold
    refine ⟨c₄, hc₁, hc₂, fun a => ?_⟩
    rw [← hiff a]
    unfold IsNeutralEpochMatched
    constructor
    · rintro ⟨K, c, s, hs, hm⟩
      exact ⟨K, c, s, hs, hm 1 (by decide) (by decide), hm 2 (by decide) (by decide),
        hm 3 (by decide) (by decide)⟩
    · rintro ⟨K, c, s, hs, h1, h2, h3⟩
      refine ⟨K, c, s, hs, fun i hi hin => ?_⟩
      rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
  · obtain ⟨⟨K, c, s, hs, hm⟩, _⟩ := genicPrf_six_four_matches_but_five_separates
    exact ⟨K, c, s, hs, fun i hi hin => hm i hi hin⟩
  · intro n hn hmatch
    obtain ⟨K, c, s, hs, hm⟩ := hmatch
    exact genicPrf_six_separates_from_neutral_of_five_le hn (isSizeFunction_piecewiseSize hs)
      (integrable_piecewise_one hs) (by norm_num : (0 : ℝ≥0) < 1) (by norm_num : (0 : ℝ) < 1)
      (fun i hi hin => by simpa using hm i hi hin)
  · intro a ha
    obtain ⟨b, hs, hm⟩ := genicPrf_five_matches_fixed_epoch_of_abs_sub_one_le ha
    exact ⟨3, gridChangePoint genicOneFiveEpochGrid b, b, hs, fun i hi hin => hm i hi hin⟩

noncomputable def truncExpDensity (a y : ℝ) : ℝ :=
  if a = 0 then 1 else a * Real.exp (a * y) / (Real.exp a - 1)

noncomputable def truncExpMoment (a : ℝ) (r : ℕ) : ℝ :=
  ∫ y in (0 : ℝ)..1, y ^ r * truncExpDensity a y

private theorem continuous_truncExpDensity (a : ℝ) : Continuous (truncExpDensity a) := by
  unfold truncExpDensity
  split_ifs <;> fun_prop

private theorem prfKernelWeight_zero (a : ℝ) : prfKernelWeight a 0 = 1 := by
  unfold prfKernelWeight
  by_cases ha : a = 0
  · simp [ha]
  · simp only [ha, ↓reduceIte, sub_zero, mul_one]
    exact div_self (one_sub_exp_ne_zero (neg_ne_zero.mpr ha))

private theorem prfKernelWeight_one (a : ℝ) : prfKernelWeight a 1 = 0 := by
  unfold prfKernelWeight
  by_cases ha : a = 0 <;> simp [ha]

private theorem hasDerivAt_prfKernelWeight (a x : ℝ) :
    HasDerivAt (prfKernelWeight a) (-truncExpDensity a x) x := by
  unfold prfKernelWeight truncExpDensity
  by_cases ha : a = 0
  · simp only [ha, ↓reduceIte]
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
    convert h using 1
    ring
  · simp only [ha, ↓reduceIte]
    have hna : -a ≠ 0 := neg_ne_zero.mpr ha
    have hd1 : 1 - Real.exp (-a) ≠ 0 := one_sub_exp_ne_zero hna
    have hd2 : Real.exp a - 1 ≠ 0 := exp_sub_one_ne_zero ha
    have hinner : HasDerivAt (fun t : ℝ => -a * (1 - t)) a x := by
      have h := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).const_mul (-a)
      convert h using 1
      ring
    have hnum : HasDerivAt (fun t : ℝ => 1 - Real.exp (-a * (1 - t)))
        (-Real.exp (-a * (1 - x)) * a) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).sub hinner.exp
      convert h using 1
      ring
    have hquot := hnum.div_const (1 - Real.exp (-a))
    convert hquot using 1
    have hexp : Real.exp a * Real.exp (-a * (1 - x)) = Real.exp (a * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hden : Real.exp a * (1 - Real.exp (-a)) = Real.exp a - 1 := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [← neg_div, div_eq_div_iff hd2 hd1]
    have hea : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
    apply mul_left_cancel₀ hea
    calc
      Real.exp a * (-(a * Real.exp (a * x)) * (1 - Real.exp (-a)))
          = -(a * Real.exp (a * x)) * (Real.exp a * (1 - Real.exp (-a))) := by ring
      _ = -(a * (Real.exp a * Real.exp (-a * (1 - x)))) * (Real.exp a - 1) := by
            rw [hexp, hden]
      _ = Real.exp a * (-Real.exp (-a * (1 - x)) * a * (Real.exp a - 1)) := by ring

theorem truncExpMoment_zero (a : ℝ) : truncExpMoment a 0 = 1 := by
  unfold truncExpMoment
  have hfun : (fun y : ℝ => y ^ 0 * truncExpDensity a y) = fun y => -(-truncExpDensity a y) := by
    funext y
    ring
  rw [hfun, intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_prfKernelWeight a x)
      ((continuous_truncExpDensity a).neg.intervalIntegrable 0 1),
    prfKernelWeight_one, prfKernelWeight_zero]
  ring

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrfBin_eq_truncExp_expect (a : ℝ) {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    genicPrfBin a n i =
      ∫ y in (0 : ℝ)..1,
        ((n.choose i : ℝ) * ∫ x in (0 : ℝ)..y, x ^ (i - 1) * (1 - x) ^ (n - i - 1)) *
          truncExpDensity a y := by
  have _ := hi
  have _ := hin
  let g : ℝ → ℝ := fun x => x ^ (i - 1) * (1 - x) ^ (n - i - 1)
  have hg : Continuous g := by dsimp [g]; fun_prop
  let v : ℝ → ℝ := fun y => (n.choose i : ℝ) * ∫ x in (0 : ℝ)..y, g x
  let v' : ℝ → ℝ := fun y => (n.choose i : ℝ) * g y
  have hv_deriv (y : ℝ) : HasDerivAt v (v' y) y :=
    ((hg.integral_hasStrictDerivAt 0 y).hasDerivAt).const_mul (n.choose i : ℝ)
  have hv_cont : Continuous v := by
    refine continuous_const.mul ?_
    exact continuous_iff_continuousAt.mpr fun y =>
      (hg.integral_hasStrictDerivAt 0 y).hasDerivAt.continuousAt
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := prfKernelWeight a) (v := v) (u' := fun y => -truncExpDensity a y) (v' := v')
    (a := (0 : ℝ)) (b := 1)
    (continuous_prfKernelWeight a).continuousOn hv_cont.continuousOn
    (fun x _ => hasDerivAt_prfKernelWeight a x) (fun x _ => hv_deriv x)
    ((continuous_truncExpDensity a).neg.intervalIntegrable 0 1)
    ((continuous_const.mul hg).intervalIntegrable 0 1)
  have hv0 : v 0 = 0 := by simp [v]
  rw [prfKernelWeight_one, prfKernelWeight_zero, hv0, zero_mul, mul_zero, sub_zero, zero_sub]
    at hparts
  have hlhs : genicPrfBin a n i = ∫ y in (0 : ℝ)..1, prfKernelWeight a y * v' y := by
    unfold genicPrfBin
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only [v', g, prfKernelWeight]
    ring
  rw [hlhs, hparts, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only [v, g]
  ring

noncomputable def genicPrfMomentCoeff (n i r : ℕ) : ℝ :=
  if i ≤ r ∧ r < n then
    (n.choose i : ℝ) * ((n - i - 1).choose (r - i) : ℝ) * (-1 : ℝ) ^ (r - i) / (r : ℝ)
  else 0

private theorem beta_primitive_eq_poly {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) (y : ℝ) :
    (n.choose i : ℝ) * (∫ x in (0 : ℝ)..y, x ^ (i - 1) * (1 - x) ^ (n - i - 1)) =
      ∑ r ∈ Icc 1 (n - 1), genicPrfMomentCoeff n i r * y ^ r := by
  have hm : n - i - 1 + 1 = n - i := by omega
  have hexpand (x : ℝ) :
      x ^ (i - 1) * (1 - x) ^ (n - i - 1) =
        ∑ k ∈ range (n - i),
          (((n - i - 1).choose k : ℝ) * (-1 : ℝ) ^ k) * x ^ (i - 1 + k) := by
    have hp := add_pow (-x) (1 : ℝ) (n - i - 1)
    rw [show -x + 1 = 1 - x by ring, hm] at hp
    rw [hp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, pow_add]
    ring
  have hint :
      (∫ x in (0 : ℝ)..y, x ^ (i - 1) * (1 - x) ^ (n - i - 1)) =
        ∑ k ∈ range (n - i),
          (((n - i - 1).choose k : ℝ) * (-1 : ℝ) ^ k / ((i + k : ℕ) : ℝ)) * y ^ (i + k) := by
    have hfun : (fun x : ℝ => x ^ (i - 1) * (1 - x) ^ (n - i - 1)) =
        fun x => ∑ k ∈ range (n - i),
          (((n - i - 1).choose k : ℝ) * (-1 : ℝ) ^ k) * x ^ (i - 1 + k) := funext hexpand
    rw [hfun, intervalIntegral.integral_finsetSum (fun k _ =>
      (Continuous.intervalIntegrable (by fun_prop) 0 y))]
    apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have hdeg : i - 1 + k + 1 = i + k := by omega
    have hcast : ((i - 1 + k : ℕ) : ℝ) + 1 = ((i + k : ℕ) : ℝ) := by exact_mod_cast hdeg
    rw [hdeg, hcast, zero_pow (by omega : i + k ≠ 0), sub_zero]
    ring
  rw [hint, Finset.mul_sum]
  have hsub : (∑ r ∈ Icc 1 (n - 1), genicPrfMomentCoeff n i r * y ^ r) =
      ∑ r ∈ Icc i (n - 1), genicPrfMomentCoeff n i r * y ^ r := by
    symm
    apply Finset.sum_subset
    · intro r hr
      simp only [Finset.mem_Icc] at hr ⊢
      omega
    · intro r hr hr'
      simp only [Finset.mem_Icc] at hr hr'
      have hnot : ¬ (i ≤ r ∧ r < n) := by omega
      simp [genicPrfMomentCoeff, hnot]
  rw [hsub]
  refine Finset.sum_bij (fun k _ => i + k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k₁ _ k₂ _ h
    omega
  · intro r hr
    rw [Finset.mem_Icc] at hr
    refine ⟨r - i, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    rw [Finset.mem_range] at hk
    have hcond : i ≤ i + k ∧ i + k < n := by omega
    simp only [genicPrfMomentCoeff, hcond, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    ring

theorem genicPrfBin_in_span_truncExpMoments (a : ℝ) {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    genicPrfBin a n i =
      ∑ r ∈ Icc 1 (n - 1), genicPrfMomentCoeff n i r * truncExpMoment a r := by
  rw [genicPrfBin_eq_truncExp_expect a hi hin]
  have hfun :
      (fun y : ℝ =>
        ((n.choose i : ℝ) * ∫ x in (0 : ℝ)..y, x ^ (i - 1) * (1 - x) ^ (n - i - 1)) *
          truncExpDensity a y) =
      fun y => ∑ r ∈ Icc 1 (n - 1),
        (genicPrfMomentCoeff n i r * (y ^ r * truncExpDensity a y)) := by
    funext y
    rw [beta_primitive_eq_poly hi hin y, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [hfun, intervalIntegral.integral_finsetSum
    (f := fun r y => genicPrfMomentCoeff n i r * (y ^ r * truncExpDensity a y))
    (fun r _ =>
      (continuous_const.mul ((continuous_id.pow r).mul
        (continuous_truncExpDensity a))).intervalIntegrable 0 1)]
  apply Finset.sum_congr rfl
  intro r _
  rw [intervalIntegral.integral_const_mul]
  rfl

noncomputable def atomicDfeSfs {k : ℕ} (w a : Fin k → ℝ) (n i : ℕ) : ℝ :=
  ∑ j, w j * genicPrfBin (a j) n i

noncomputable def atomicMass {m : ℕ} (w a : Fin m → ℝ) (s : ℝ) : ℝ :=
  ∑ j : Fin m, if a j = s then w j else 0

private theorem exists_ne_zero_ker_fin {k m : ℕ} (hmk : m < k)
    (T : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ)) : ∃ v : Fin k → ℝ, v ≠ 0 ∧ T v = 0 := by
  have hnotinj : ¬ Function.Injective T := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_fin] at hle
    omega
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨v₁, v₂, heq, hne⟩ := hnotinj
  refine ⟨v₁ - v₂, sub_ne_zero.mpr hne, ?_⟩
  rw [map_sub, heq, sub_self]

private theorem atomicMass_apply_of_injective {m : ℕ} {w a : Fin m → ℝ}
    (ha : Function.Injective a) (j : Fin m) :
    atomicMass w a (a j) = w j := by
  unfold atomicMass
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hne : a i ≠ a j := fun h => hij (ha h)
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ j) hnot

private theorem prfKernelWeight_pos_of_lt_one (a : ℝ) {x : ℝ} (hx : x < 1) :
    0 < prfKernelWeight a x := by
  unfold prfKernelWeight
  rcases lt_trichotomy a 0 with hneg | rfl | hpos
  · simp only [hneg.ne, ↓reduceIte]
    have h1 : 1 < Real.exp (-a * (1 - x)) :=
      Real.one_lt_exp_iff.mpr (mul_pos (neg_pos.mpr hneg) (sub_pos.mpr hx))
    have h2 : 1 < Real.exp (-a) := Real.one_lt_exp_iff.mpr (neg_pos.mpr hneg)
    exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  · simp only [↓reduceIte]
    linarith
  · simp only [hpos.ne', ↓reduceIte]
    have h1 : Real.exp (-a * (1 - x)) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hpos) (sub_pos.mpr hx))
    have h2 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hpos)
    exact div_pos (by linarith) (by linarith)

private theorem genicPrfBin_pos (a : ℝ) {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    0 < genicPrfBin a n i := by
  have _ := hi
  have hchoose : (0 : ℝ) < (n.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hin.le
  have hcont : Continuous (fun x : ℝ =>
      x ^ (i - 1) * (1 - x) ^ (n - i - 1) * prfKernelWeight a x) :=
    ((continuous_id.pow _).mul ((continuous_const.sub continuous_id).pow _)).mul
      (continuous_prfKernelWeight a)
  have hint : 0 < ∫ x in (0 : ℝ)..1,
      x ^ (i - 1) * (1 - x) ^ (n - i - 1) * prfKernelWeight a x := by
    apply intervalIntegral.integral_pos (by norm_num) hcont.continuousOn
    · intro x hx
      have h1 : 0 ≤ x ^ (i - 1) := pow_nonneg hx.1.le _
      have h2 : 0 ≤ (1 - x) ^ (n - i - 1) := pow_nonneg (sub_nonneg.mpr hx.2) _
      have h3 : 0 ≤ prfKernelWeight a x := by
        by_cases hx1 : x = 1
        · rw [hx1, prfKernelWeight_one]
        · exact (prfKernelWeight_pos_of_lt_one a (lt_of_le_of_ne hx.2 hx1)).le
      positivity
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      have h1 : (0 : ℝ) < (1 / 2 : ℝ) ^ (i - 1) := by positivity
      have h2 : (0 : ℝ) < (1 - (1 / 2 : ℝ)) ^ (n - i - 1) := by norm_num
      have h3 : 0 < prfKernelWeight a (1 / 2) := prfKernelWeight_pos_of_lt_one a (by norm_num)
      positivity
  exact mul_pos hchoose hint

theorem dfe_nonidentifiable_known_theta {n k : ℕ} (hn : 1 ≤ n) (hk : n + 1 ≤ k)
    (w a : Fin k → ℝ) (ha : Function.Injective a)
    (hw_pos : ∀ j, 0 < w j) (hw_sum : ∑ j, w j = 1) :
    ∃ w' : Fin k → ℝ, w' ≠ w ∧ (∀ j, 0 < w' j) ∧ ∑ j, w' j = 1 ∧
      (∃ s : ℝ, atomicMass w' a s ≠ atomicMass w a s) ∧
      ∀ i, 1 ≤ i → i < n → atomicDfeSfs w' a n i = atomicDfeSfs w a n i := by
  let T : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v r =>
        if r.val = 0 then ∑ j, v j else ∑ j, v j * genicPrfBin (a j) n r.val
      map_add' := fun u v => by
        funext r
        by_cases hr : r.val = 0 <;> simp [hr, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        funext r
        by_cases hr : r.val = 0 <;> simp [hr, Finset.mul_sum, mul_assoc] }
  obtain ⟨v, hv_ne, hv_ker⟩ := exists_ne_zero_ker_fin (by omega : n < k) T
  have hv_sum : ∑ j, v j = 0 := by
    have h0 := congrFun hv_ker ⟨0, by omega⟩
    simpa [T] using h0
  have hv_bin (i : ℕ) (hi : 1 ≤ i) (hin : i < n) :
      ∑ j, v j * genicPrfBin (a j) n i = 0 := by
    have h1 := congrFun hv_ker ⟨i, hin⟩
    have hi0 : i ≠ 0 := by omega
    simpa [T, hi0] using h1
  have hkne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let m : ℝ := Finset.univ.inf' hkne w
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hkne).mpr fun j _ => hw_pos j
  have hm_le (j : Fin k) : m ≤ w j := Finset.inf'_le w (Finset.mem_univ j)
  let M : ℝ := ∑ j, |v j|
  have hM_pos : 0 < M := by
    have hex : ∃ j : Fin k, v j ≠ 0 := by
      by_contra! h
      exact hv_ne (funext h)
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.sum_pos' (fun j _ => abs_nonneg _) ⟨j₀, Finset.mem_univ _, abs_pos.mpr hj₀⟩
  let ε : ℝ := m / (2 * M)
  have hε_pos : 0 < ε := div_pos hm_pos (by positivity)
  let w' : Fin k → ℝ := fun j => w j + ε * v j
  have hw'_ne : w' ≠ w := by
    intro heq
    apply hv_ne
    funext j
    have hj := congrFun heq j
    dsimp [w'] at hj
    have hmul : ε * v j = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hε_pos.ne'
  refine ⟨w', hw'_ne, ?_, ?_, ?_, ?_⟩
  · intro j
    have hle : |v j| ≤ M :=
      Finset.single_le_sum (f := fun i => |v i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
    have hbound : |ε * v j| ≤ m / 2 := by
      rw [abs_mul, abs_of_pos hε_pos]
      dsimp [ε]
      calc
        m / (2 * M) * |v j| ≤ m / (2 * M) * M :=
          mul_le_mul_of_nonneg_left hle (by positivity)
        _ = m / 2 := by field_simp [hM_pos.ne']
    have hneg : -(m / 2) ≤ ε * v j := (abs_le.mp hbound).1
    have hmj := hm_le j
    dsimp [w']
    linarith
  · simp only [w', Finset.sum_add_distrib, ← Finset.mul_sum, hv_sum, hw_sum, mul_zero, add_zero]
  · have hex : ∃ j : Fin k, w' j ≠ w j := by
      by_contra! h
      exact hw'_ne (funext h)
    obtain ⟨j₀, hj₀⟩ := hex
    refine ⟨a j₀, ?_⟩
    rw [atomicMass_apply_of_injective ha j₀, atomicMass_apply_of_injective ha j₀]
    exact hj₀
  · intro i hi hin
    unfold atomicDfeSfs
    simp only [w', add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
      hv_bin i hi hin, mul_zero, add_zero]

theorem dfe_nonidentifiable_known_theta_witness {n k : ℕ} (hn : 1 ≤ n) (hk : n + 1 ≤ k) :
    ∃ (a w₁ w₂ : Fin k → ℝ), Function.Injective a ∧
      (∀ j, 0 < w₁ j) ∧ ∑ j, w₁ j = 1 ∧
      (∀ j, 0 < w₂ j) ∧ ∑ j, w₂ j = 1 ∧
      w₂ ≠ w₁ ∧ (∃ s : ℝ, atomicMass w₂ a s ≠ atomicMass w₁ a s) ∧
      ∀ i, 1 ≤ i → i < n → atomicDfeSfs w₂ a n i = atomicDfeSfs w₁ a n i := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let a : Fin k → ℝ := fun j => (j.val : ℝ)
  let w₁ : Fin k → ℝ := fun _ => 1 / (k : ℝ)
  have ha : Function.Injective a := fun i j hij => Fin.ext (Nat.cast_injective hij)
  have hw₁_pos : ∀ j : Fin k, 0 < w₁ j := fun _ => div_pos one_pos hk_pos
  have hw₁_sum : ∑ j : Fin k, w₁ j = 1 := by
    simp [w₁, hk_pos.ne']
  obtain ⟨w₂, hne, hw₂_pos, hw₂_sum, hmass, hsfs⟩ :=
    dfe_nonidentifiable_known_theta hn hk w₁ a ha hw₁_pos hw₁_sum
  exact ⟨a, w₁, w₂, ha, hw₁_pos, hw₁_sum, hw₂_pos, hw₂_sum, hne, hmass, hsfs⟩

theorem dfe_nonidentifiable_unknown_theta {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k)
    {θ₁ : ℝ} (hθ₁ : 0 < θ₁) (w₁ a : Fin k → ℝ) (ha : Function.Injective a)
    (hw₁_pos : ∀ j, 0 < w₁ j) (hw₁_sum : ∑ j, w₁ j = 1) :
    ∃ (θ₂ : ℝ) (w₂ : Fin k → ℝ),
      0 < θ₂ ∧ (∀ j, 0 < w₂ j) ∧ ∑ j, w₂ j = 1 ∧
      (θ₂, w₂) ≠ (θ₁, w₁) ∧
      (2 ≤ n → ∃ s : ℝ, atomicMass w₂ a s ≠ atomicMass w₁ a s) ∧
      ∀ i, 1 ≤ i → i < n →
        θ₂ * atomicDfeSfs w₂ a n i = θ₁ * atomicDfeSfs w₁ a n i := by
  have _ := hw₁_sum
  let T : (Fin k → ℝ) →ₗ[ℝ] (Fin (n - 1) → ℝ) :=
    { toFun := fun v r => ∑ j, v j * genicPrfBin (a j) n (r.val + 1)
      map_add' := fun u v => by
        funext r
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        funext r
        simp [Finset.mul_sum, mul_assoc] }
  obtain ⟨v, hv_ne, hv_ker⟩ := exists_ne_zero_ker_fin (by omega : n - 1 < k) T
  have hv_bin (i : ℕ) (hi : 1 ≤ i) (hin : i < n) :
      ∑ j, v j * genicPrfBin (a j) n i = 0 := by
    have h1 := congrFun hv_ker ⟨i - 1, by omega⟩
    have hsub : i - 1 + 1 = i := by omega
    simpa [T, hsub] using h1
  have hkne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let m : ℝ := Finset.univ.inf' hkne w₁
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hkne).mpr fun j _ => hw₁_pos j
  have hm_le (j : Fin k) : m ≤ w₁ j := Finset.inf'_le w₁ (Finset.mem_univ j)
  let M : ℝ := ∑ j, |v j|
  have hM_pos : 0 < M := by
    have hex : ∃ j : Fin k, v j ≠ 0 := by
      by_contra! h
      exact hv_ne (funext h)
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.sum_pos' (fun j _ => abs_nonneg _) ⟨j₀, Finset.mem_univ _, abs_pos.mpr hj₀⟩
  let ε : ℝ := m / (2 * M)
  have hε_pos : 0 < ε := div_pos hm_pos (by positivity)
  let u : Fin k → ℝ := fun j => w₁ j + ε * v j
  have hu_pos (j : Fin k) : 0 < u j := by
    have hle : |v j| ≤ M :=
      Finset.single_le_sum (f := fun i => |v i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
    have hbound : |ε * v j| ≤ m / 2 := by
      rw [abs_mul, abs_of_pos hε_pos]
      dsimp [ε]
      calc
        m / (2 * M) * |v j| ≤ m / (2 * M) * M :=
          mul_le_mul_of_nonneg_left hle (by positivity)
        _ = m / 2 := by field_simp [hM_pos.ne']
    have hneg : -(m / 2) ≤ ε * v j := (abs_le.mp hbound).1
    have hmj := hm_le j
    dsimp [u]
    linarith
  let S : ℝ := ∑ j, u j
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun j _ => hu_pos j) hkne
  let θ₂ : ℝ := θ₁ * S
  let w₂ : Fin k → ℝ := fun j => u j / S
  refine ⟨θ₂, w₂, mul_pos hθ₁ hS_pos, fun j => div_pos (hu_pos j) hS_pos, ?_, ?_, ?_, ?_⟩
  · dsimp [w₂]
    rw [← Finset.sum_div, div_self hS_pos.ne']
  · intro heq
    have hθeq : θ₂ = θ₁ := congrArg Prod.fst heq
    have hweq : w₂ = w₁ := congrArg Prod.snd heq
    have hS1 : S = 1 := by
      have : θ₁ * S = θ₁ * 1 := by simpa [θ₂] using hθeq
      exact mul_left_cancel₀ hθ₁.ne' this
    apply hv_ne
    funext j
    have hj := congrFun hweq j
    simp only [w₂, hS1, div_one, u] at hj
    have hmul : ε * v j = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hε_pos.ne'
  · intro hn2
    have hw_ne : w₂ ≠ w₁ := by
      intro hweq
      have hscaled (j : Fin k) : ε * v j = (S - 1) * w₁ j := by
        have hj := congrFun hweq j
        dsimp [w₂, u] at hj
        have hmul : w₁ j + ε * v j = w₁ j * S := (div_eq_iff hS_pos.ne').mp hj
        linarith
      have hsum1 : ∑ j : Fin k, (ε * v j) * genicPrfBin (a j) n 1 = 0 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, hv_bin 1 le_rfl (by omega), mul_zero]
      have hsum2 : ∑ j : Fin k, ((S - 1) * w₁ j) * genicPrfBin (a j) n 1 =
          (S - 1) * ∑ j : Fin k, w₁ j * genicPrfBin (a j) n 1 := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
      have hpos_sfs : 0 < ∑ j : Fin k, w₁ j * genicPrfBin (a j) n 1 :=
        Finset.sum_pos (fun j _ => mul_pos (hw₁_pos j) (genicPrfBin_pos (a j) le_rfl (by omega)))
          hkne
      have hzero : (S - 1) * ∑ j : Fin k, w₁ j * genicPrfBin (a j) n 1 = 0 := by
        rw [← hsum2]
        simpa only [hscaled] using hsum1
      have hS1 : S = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hpos_sfs.ne')
      apply hv_ne
      funext j
      have hj := hscaled j
      rw [hS1, sub_self, zero_mul] at hj
      exact (mul_eq_zero.mp hj).resolve_left hε_pos.ne'
    have hex : ∃ j : Fin k, w₂ j ≠ w₁ j := by
      by_contra! h
      exact hw_ne (funext h)
    obtain ⟨j₀, hj₀⟩ := hex
    refine ⟨a j₀, ?_⟩
    rw [atomicMass_apply_of_injective ha j₀, atomicMass_apply_of_injective ha j₀]
    exact hj₀
  · intro i hi hin
    unfold atomicDfeSfs
    dsimp only [θ₂, w₂]
    rw [mul_assoc, Finset.mul_sum]
    have hterm :
        (∑ j : Fin k, S * (u j / S * genicPrfBin (a j) n i)) =
          ∑ j : Fin k, u j * genicPrfBin (a j) n i := by
      apply Finset.sum_congr rfl
      intro j _
      field_simp [hS_pos.ne']
    rw [hterm]
    congr 1
    simp only [u, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
      hv_bin i hi hin, mul_zero, add_zero]

theorem dfe_nonidentifiable_unknown_theta_witness {n k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k)
    {θ₁ : ℝ} (hθ₁ : 0 < θ₁) :
    ∃ (θ₂ : ℝ) (a w₁ w₂ : Fin k → ℝ),
      0 < θ₂ ∧ Function.Injective a ∧
      (∀ j, 0 < w₁ j) ∧ ∑ j, w₁ j = 1 ∧
      (∀ j, 0 < w₂ j) ∧ ∑ j, w₂ j = 1 ∧
      (θ₂, w₂) ≠ (θ₁, w₁) ∧
      (∃ s : ℝ, atomicMass w₂ a s ≠ atomicMass w₁ a s) ∧
      ∀ i, 1 ≤ i → i < n →
        θ₂ * atomicDfeSfs w₂ a n i = θ₁ * atomicDfeSfs w₁ a n i := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let a : Fin k → ℝ := fun j => (j.val : ℝ)
  let w₁ : Fin k → ℝ := fun _ => 1 / (k : ℝ)
  have ha : Function.Injective a := fun i j hij => Fin.ext (Nat.cast_injective hij)
  have hw₁_pos : ∀ j : Fin k, 0 < w₁ j := fun _ => div_pos one_pos hk_pos
  have hw₁_sum : ∑ j : Fin k, w₁ j = 1 := by
    simp [w₁, hk_pos.ne']
  obtain ⟨θ₂, w₂, hθ₂, hw₂_pos, hw₂_sum, hne, hmass, hsfs⟩ :=
    dfe_nonidentifiable_unknown_theta (by omega) hk hθ₁ w₁ a ha hw₁_pos hw₁_sum
  exact ⟨θ₂, a, w₁, w₂, hθ₂, ha, hw₁_pos, hw₁_sum, hw₂_pos, hw₂_sum, hne, hmass hn, hsfs⟩

theorem exp_linear_comb_roots_le :
    ∀ {m : ℕ} (c a : Fin m → ℝ), Function.Injective a → (∃ j, c j ≠ 0) →
      ∀ S : Finset ℝ, (∀ y ∈ S, ∑ j : Fin m, c j * Real.exp (a j * y) = 0) →
        S.card < m
  | 0, _, _, _, ⟨j, _⟩, _, _ => Fin.elim0 j
  | m + 1, c, a, ha, hc, S, hS => by
    by_cases hc0 : c 0 = 0
    · have hc' : ∃ j : Fin m, c j.succ ≠ 0 := by
        obtain ⟨j, hj⟩ := hc
        refine Fin.cases ?_ (fun i hi => ⟨i, hi⟩) j hj
        intro h0
        exact absurd hc0 h0
      have hS' : ∀ y ∈ S, ∑ j : Fin m, c j.succ * Real.exp (a j.succ * y) = 0 := by
        intro y hy
        have h := hS y hy
        rw [Fin.sum_univ_succ, hc0, zero_mul, zero_add] at h
        exact h
      exact Nat.lt_succ_of_lt
        (exp_linear_comb_roots_le (c ∘ Fin.succ) (a ∘ Fin.succ)
          (ha.comp (Fin.succ_injective m)) hc' S hS')
    · by_contra hge
      push Not at hge
      let c' : Fin m → ℝ := fun j => c j.succ * (a j.succ - a 0)
      let a' : Fin m → ℝ := fun j => a j.succ - a 0
      by_cases hc' : ∃ j : Fin m, c' j ≠ 0
      · let g : ℝ → ℝ := fun y => c 0 + ∑ j : Fin m, c j.succ * Real.exp (a' j * y)
        let g' : ℝ → ℝ := fun y => ∑ j : Fin m, c' j * Real.exp (a' j * y)
        have hg_deriv (y : ℝ) : HasDerivAt g (g' y) y := by
          have hsum : HasDerivAt (fun t : ℝ => ∑ j : Fin m, c j.succ * Real.exp (a' j * t))
              (g' y) y := by
            have ht (j : Fin m) : HasDerivAt (fun t : ℝ => c j.succ * Real.exp (a' j * t))
                (c' j * Real.exp (a' j * y)) y := by
              have h1 := ((hasDerivAt_id' y).const_mul (a' j)).exp.const_mul (c j.succ)
              convert h1 using 1
              dsimp [c', a']
              ring
            have htot := HasDerivAt.fun_sum (u := Finset.univ)
              (fun j _ => ht j)
            simpa [g'] using htot
          have hadd := (hasDerivAt_const y (c 0)).add hsum
          convert hadd using 1
          ring
        have hg_zero (y : ℝ) (hy : y ∈ S) : g y = 0 := by
          have h := hS y hy
          have hmul : Real.exp (-a 0 * y) * (∑ j : Fin (m + 1), c j * Real.exp (a j * y)) = 0 := by
            rw [h, mul_zero]
          rw [Fin.sum_univ_succ, mul_add, ← mul_assoc, mul_comm (Real.exp (-a 0 * y)) (c 0),
            mul_assoc, ← Real.exp_add, show -a 0 * y + a 0 * y = 0 by ring, Real.exp_zero,
            mul_one, Finset.mul_sum] at hmul
          convert hmul using 2
          apply Finset.sum_congr rfl
          intro j _
          rw [← mul_assoc, mul_comm (Real.exp (-a 0 * y)) (c j.succ), mul_assoc, ← Real.exp_add]
          congr 2
          dsimp [a']
          ring
        have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun y =>
          (hg_deriv y).continuousAt
        let e : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
        have hrolle (p : Fin (S.card - 1)) :
            ∃ z ∈ Ioo (e ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.sub_le _ _)⟩)
              (e ⟨p.val + 1, Nat.add_lt_of_lt_sub p.isLt⟩), g' z = 0 := by
          let i₁ : Fin S.card := ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.sub_le _ _)⟩
          let i₂ : Fin S.card := ⟨p.val + 1, Nat.add_lt_of_lt_sub p.isLt⟩
          have hlt : e i₁ < e i₂ := e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self p.val))
          have h1 : g (e i₁) = 0 := hg_zero _ (Finset.orderEmbOfFin_mem S rfl i₁)
          have h2 : g (e i₂) = 0 := hg_zero _ (Finset.orderEmbOfFin_mem S rfl i₂)
          obtain ⟨z, hz, hdz⟩ := exists_deriv_eq_zero hlt hg_cont.continuousOn (h1.trans h2.symm)
          exact ⟨z, hz, by rwa [(hg_deriv z).deriv] at hdz⟩
        choose z hz_mem hz_zero using hrolle
        have hz_strict : StrictMono z := by
          intro p q hpq
          have h1 : z p < e ⟨p.val + 1, Nat.add_lt_of_lt_sub p.isLt⟩ := (hz_mem p).2
          have h2 : e ⟨p.val + 1, Nat.add_lt_of_lt_sub p.isLt⟩ ≤
              e ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.sub_le _ _)⟩ :=
            e.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hpq))
          have h3 : e ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.sub_le _ _)⟩ < z q := (hz_mem q).1
          exact h1.trans_le h2 |>.trans h3
        let S' : Finset ℝ := Finset.univ.image z
        have hS'_card : S'.card = S.card - 1 := by
          rw [Finset.card_image_of_injective _ hz_strict.injective, Finset.card_fin]
        have ha'_inj : Function.Injective a' := by
          intro i j hij
          have heq : a i.succ = a j.succ := sub_left_inj.mp hij
          exact Fin.succ_injective m (ha heq)
        have hS'_zero : ∀ y ∈ S', ∑ j : Fin m, c' j * Real.exp (a' j * y) = 0 := by
          intro y hy
          obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hy
          exact hz_zero p
        have hlt := exp_linear_comb_roots_le c' a' ha'_inj hc' S' hS'_zero
        omega
      · push Not at hc'
        have hcz (j : Fin m) : c j.succ = 0 := by
          have hne : a j.succ - a 0 ≠ 0 := by
            intro heq
            have h0 : a j.succ = a 0 := sub_eq_zero.mp heq
            exact Fin.succ_ne_zero j (ha h0)
          exact (mul_eq_zero.mp (hc' j)).resolve_right hne
        have hne_S : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨y, hy⟩ := hne_S
        have h0 := hS y hy
        rw [Fin.sum_univ_succ] at h0
        have hrest : ∑ j : Fin m, c j.succ * Real.exp (a j.succ * y) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hcz j, zero_mul]
        rw [hrest, add_zero] at h0
        exact (mul_ne_zero hc0 (Real.exp_pos _).ne') h0

private theorem exists_poly_coeffs_prod_sub {ι : Type*} (J : Finset ι) (f : ι → ℝ) :
    ∃ q : ℕ → ℝ, ∀ y : ℝ, (∏ j ∈ J, (y - f j)) = ∑ r ∈ range (J.card + 1), q r * y ^ r := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨fun r => if r = 0 then 1 else 0, fun y => ?_⟩
    simp
  | @insert a s has ih =>
    obtain ⟨q, hq⟩ := ih
    let d := s.card
    let q' : ℕ → ℝ := fun r =>
      (if r = 0 then 0 else if r ≤ d + 1 then q (r - 1) else 0) -
        (if r ≤ d then f a * q r else 0)
    refine ⟨q', fun y => ?_⟩
    rw [Finset.prod_insert has, hq y, Finset.card_insert_of_notMem has]
    have hsplit :
        (y - f a) * (∑ r ∈ range (d + 1), q r * y ^ r) =
          (∑ r ∈ range (d + 1), q r * y ^ (r + 1)) -
            ∑ r ∈ range (d + 1), (f a * q r) * y ^ r := by
      rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro r _
        rw [pow_succ]
        ring
      · apply Finset.sum_congr rfl
        intro r _
        ring
    rw [hsplit]
    have h1 :
        (∑ r ∈ range (d + 1 + 1),
          (if r = 0 then (0 : ℝ) else if r ≤ d + 1 then q (r - 1) else 0) * y ^ r) =
          ∑ r ∈ range (d + 1), q r * y ^ (r + 1) := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      apply Finset.sum_congr rfl
      intro r hr
      have hr' : r + 1 ≤ d + 1 := by rw [Finset.mem_range] at hr; omega
      simp [hr']
    have h2 :
        (∑ r ∈ range (d + 1 + 1), (if r ≤ d then f a * q r else 0) * y ^ r) =
          ∑ r ∈ range (d + 1), (f a * q r) * y ^ r := by
      rw [Finset.sum_range_succ]
      simp only [show ¬ d + 1 ≤ d by omega, ↓reduceIte, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro r hr
      have hr' : r ≤ d := by rw [Finset.mem_range] at hr; omega
      simp [hr']
    change _ = ∑ r ∈ range (d + 1 + 1), q' r * y ^ r
    simp only [q', sub_mul, Finset.sum_sub_distrib, h1, h2]

private theorem sign_prod_sub_eq {n : ℕ} (z : Fin n → ℝ) (hz : StrictMono z)
    (J : Finset (Fin n)) (k : Fin (n + 1)) (y : ℝ)
    (hy_lo : ∀ j : Fin n, j.val < k.val → z j < y)
    (hy_hi : ∀ j : Fin n, k.val ≤ j.val → y < z j) :
    0 < (-1 : ℝ) ^ (J.filter (fun j => k.val ≤ j.val)).card * ∏ j ∈ J, (y - z j) := by
  have _ := hz
  have hpart :
      (∏ j ∈ J, (y - z j)) =
        (∏ j ∈ J.filter (fun j => k.val ≤ j.val), (y - z j)) *
          (∏ j ∈ J.filter (fun j => ¬ k.val ≤ j.val), (y - z j)) :=
    (Finset.prod_filter_mul_prod_filter_not J (fun j => k.val ≤ j.val) _).symm
  rw [hpart, ← mul_assoc]
  have h1 : 0 < (-1 : ℝ) ^ (J.filter (fun j => k.val ≤ j.val)).card *
      ∏ j ∈ J.filter (fun j => k.val ≤ j.val), (y - z j) := by
    have hprod :
        (-1 : ℝ) ^ (J.filter (fun j => k.val ≤ j.val)).card *
            ∏ j ∈ J.filter (fun j => k.val ≤ j.val), (y - z j) =
          ∏ j ∈ J.filter (fun j => k.val ≤ j.val), (z j - y) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      ring
    rw [hprod]
    exact Finset.prod_pos fun j hj => sub_pos.mpr (hy_hi j (Finset.mem_filter.mp hj).2)
  have h2 : 0 < ∏ j ∈ J.filter (fun j => ¬ k.val ≤ j.val), (y - z j) := by
    refine Finset.prod_pos fun j hj => sub_pos.mpr (hy_lo j ?_)
    have hnot := (Finset.mem_filter.mp hj).2
    omega
  exact mul_pos h1 h2

theorem truncExp_moments_unique_of_atoms {m : ℕ} (c a : Fin m → ℝ)
    (ha : Function.Injective a)
    (hmom : ∀ r < m, ∑ j : Fin m, c j * truncExpMoment (a j) r = 0) :
    c = 0 := by
  by_contra hc_ne
  have hc_ex : ∃ j : Fin m, c j ≠ 0 := by
    by_contra! h
    exact hc_ne (funext h)
  let d : Fin m → ℝ := fun j =>
    if a j = 0 then c j else c j * (a j / (Real.exp (a j) - 1))
  have hd_ex : ∃ j : Fin m, d j ≠ 0 := by
    obtain ⟨j, hj⟩ := hc_ex
    refine ⟨j, ?_⟩
    dsimp [d]
    split_ifs with h0
    · exact hj
    · exact mul_ne_zero hj (div_ne_zero h0 (exp_sub_one_ne_zero h0))
  let h : ℝ → ℝ := fun y => ∑ j : Fin m, c j * truncExpDensity (a j) y
  have hh_eq (y : ℝ) : h y = ∑ j : Fin m, d j * Real.exp (a j * y) := by
    apply Finset.sum_congr rfl
    intro j _
    dsimp [d, truncExpDensity]
    split_ifs with h0
    · simp [h0]
    · ring
  have hh_cont : Continuous h := by
    refine continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_truncExpDensity (a j))
  have hh_mom (r : ℕ) (hr : r < m) : (∫ y in (0 : ℝ)..1, y ^ r * h y) = 0 := by
    have hfun : (fun y : ℝ => y ^ r * h y) =
        fun y => ∑ j : Fin m, c j * (y ^ r * truncExpDensity (a j) y) := by
      funext y
      dsimp [h]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hfun, intervalIntegral.integral_finsetSum
      (f := fun j y => c j * (y ^ r * truncExpDensity (a j) y))
      (fun j _ =>
        (continuous_const.mul ((continuous_id.pow r).mul
          (continuous_truncExpDensity (a j)))).intervalIntegrable 0 1)]
    have hsum : (∑ j : Fin m, ∫ y in (0 : ℝ)..1, c j * (y ^ r * truncExpDensity (a j) y)) =
        ∑ j : Fin m, c j * truncExpMoment (a j) r := by
      apply Finset.sum_congr rfl
      intro j _
      rw [intervalIntegral.integral_const_mul]
      rfl
    rw [hsum, hmom r hr]
  let Zset : Set ℝ := {y ∈ Ioo (0 : ℝ) 1 | h y = 0}
  have hZfin : Zset.Finite := by
    by_contra hinf
    have hinf' : Zset.Infinite := hinf
    obtain ⟨S, hSsub, hScard⟩ := hinf'.exists_subset_card_eq m
    have hSzero : ∀ y ∈ S, ∑ j : Fin m, d j * Real.exp (a j * y) = 0 := by
      intro y hy
      rw [← hh_eq y]
      exact (hSsub hy).2
    have hlt := exp_linear_comb_roots_le d a ha hd_ex S hSzero
    omega
  let Z : Finset ℝ := hZfin.toFinset
  have hZcard : Z.card < m := by
    apply exp_linear_comb_roots_le d a ha hd_ex Z
    intro y hy
    rw [← hh_eq y]
    exact (hZfin.mem_toFinset.mp hy).2
  let z : Fin Z.card ↪o ℝ := Z.orderEmbOfFin rfl
  have hz_mem (j : Fin Z.card) : z j ∈ Ioo (0 : ℝ) 1 :=
    (hZfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem Z rfl j)).1
  let ep : Fin (Z.card + 2) → ℝ := fun k =>
    if h0 : k.val = 0 then 0
    else if h1 : k.val ≤ Z.card then z ⟨k.val - 1, by omega⟩
    else 1
  have hep_strict : StrictMono ep := by
    intro i j hij
    dsimp [ep]
    split_ifs with hi0 hj0 hi1 hj1 hj1'
    · omega
    · exact (hz_mem _).1
    · norm_num
    · omega
    · exact z.strictMono (show (⟨i.val - 1, _⟩ : Fin Z.card) < ⟨j.val - 1, _⟩ by
        change i.val - 1 < j.val - 1; omega)
    · exact (hz_mem _).2
    · omega
    · omega
    · omega
  have hno_zero (k : Fin (Z.card + 1)) (y : ℝ)
      (hy1 : ep ⟨k.val, by omega⟩ < y) (hy2 : y < ep ⟨k.val + 1, by omega⟩) : h y ≠ 0 := by
    intro h0
    have hy01 : y ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · have hle : (0 : ℝ) ≤ ep ⟨k.val, by omega⟩ := by
          have := hep_strict.monotone
            (show (⟨0, by omega⟩ : Fin (Z.card + 2)) ≤ ⟨k.val, by omega⟩ from Nat.zero_le _)
          simpa [ep] using this
        exact hle.trans_lt hy1
      · have hle : ep ⟨k.val + 1, by omega⟩ ≤ 1 := by
          have := hep_strict.monotone
            (show (⟨k.val + 1, by omega⟩ : Fin (Z.card + 2)) ≤ ⟨Z.card + 1, by omega⟩ by
              change k.val + 1 ≤ Z.card + 1; omega)
          simpa [ep] using this
        exact hy2.trans_le hle
    have hyZ : y ∈ Z := hZfin.mem_toFinset.mpr ⟨hy01, h0⟩
    have hrange : y ∈ Set.range z := by
      rw [Finset.range_orderEmbOfFin Z rfl]
      exact hyZ
    obtain ⟨j, rfl⟩ := hrange
    have hej : z j = ep ⟨j.val + 1, by omega⟩ := by
      have h2 : j.val + 1 ≤ Z.card := by omega
      simp [ep, h2]
    rw [hej] at hy1 hy2
    have hlt1 : k.val < j.val + 1 := hep_strict.lt_iff_lt.mp hy1
    have hlt2 : j.val + 1 < k.val + 1 := hep_strict.lt_iff_lt.mp hy2
    omega
  let mid (k : Fin (Z.card + 1)) : ℝ :=
    (ep ⟨k.val, by omega⟩ + ep ⟨k.val + 1, by omega⟩) / 2
  have hmid_mem (k : Fin (Z.card + 1)) :
      ep ⟨k.val, by omega⟩ < mid k ∧ mid k < ep ⟨k.val + 1, by omega⟩ := by
    have hlt : ep ⟨k.val, by omega⟩ < ep ⟨k.val + 1, by omega⟩ :=
      hep_strict (show (⟨k.val, by omega⟩ : Fin (Z.card + 2)) < ⟨k.val + 1, by omega⟩ by
        change k.val < k.val + 1; omega)
    constructor <;> dsimp [mid] <;> linarith
  let sgn (k : Fin (Z.card + 1)) : ℝ := if 0 < h (mid k) then 1 else -1
  have hsgn_pm (k : Fin (Z.card + 1)) : sgn k = 1 ∨ sgn k = -1 := by
    dsimp [sgn]; split_ifs <;> simp
  have hsgn_mid (k : Fin (Z.card + 1)) : 0 < sgn k * h (mid k) := by
    have hne := hno_zero k (mid k) (hmid_mem k).1 (hmid_mem k).2
    dsimp [sgn]
    split_ifs with hp
    · linarith
    · have hn : h (mid k) < 0 := lt_of_le_of_ne (le_of_not_gt hp) hne
      linarith
  have hsgn_interval (k : Fin (Z.card + 1)) (y : ℝ)
      (hy1 : ep ⟨k.val, by omega⟩ < y) (hy2 : y < ep ⟨k.val + 1, by omega⟩) :
      0 < sgn k * h y := by
    by_contra hle
    push Not at hle
    have hne : h y ≠ 0 := hno_zero k y hy1 hy2
    have hsgn_ne : sgn k ≠ 0 := by rcases hsgn_pm k with h1 | h1 <;> rw [h1] <;> norm_num
    have hlt : sgn k * h y < 0 := lt_of_le_of_ne hle (mul_ne_zero hsgn_ne hne)
    have hpos := hsgn_mid k
    have hf_cont : Continuous (fun t => sgn k * h t) := continuous_const.mul hh_cont
    have h0mem : (0 : ℝ) ∈ Icc (sgn k * h y) (sgn k * h (mid k)) := ⟨hlt.le, hpos.le⟩
    obtain ⟨w, hw, hfw⟩ := intermediate_value_uIcc hf_cont.continuousOn (by
      exact Set.Icc_subset_uIcc h0mem)
    have hw_lo : ep ⟨k.val, by omega⟩ < w := by
      rcases le_total y (mid k) with hord | hord
      · rw [uIcc_of_le hord] at hw
        exact hy1.trans_le hw.1
      · rw [uIcc_of_ge hord] at hw
        exact (hmid_mem k).1.trans_le hw.1
    have hw_hi : w < ep ⟨k.val + 1, by omega⟩ := by
      rcases le_total y (mid k) with hord | hord
      · rw [uIcc_of_le hord] at hw
        exact hw.2.trans_lt (hmid_mem k).2
      · rw [uIcc_of_ge hord] at hw
        exact hw.2.trans_lt hy2
    exact hno_zero k w hw_lo hw_hi ((mul_eq_zero.mp hfw).resolve_left hsgn_ne)
  let J : Finset (Fin Z.card) :=
    Finset.univ.filter fun j => sgn ⟨j.val, by omega⟩ ≠ sgn ⟨j.val + 1, by omega⟩
  let P : ℝ → ℝ := fun y => sgn 0 * (-1 : ℝ) ^ J.card * ∏ j ∈ J, (y - z j)
  have hparity (k : Fin (Z.card + 1)) :
      sgn 0 * (-1 : ℝ) ^ (J.filter fun j => j.val < k.val).card = sgn k := by
    obtain ⟨kv, hkv⟩ := k
    induction kv with
    | zero =>
      have hemp : J.filter (fun j : Fin Z.card => j.val < 0) = ∅ := by
        ext j; simp
      rw [hemp, Finset.card_empty, pow_zero, mul_one]
      rfl
    | succ kv ih =>
      have hprev := ih (by omega)
      let j₀ : Fin Z.card := ⟨kv, by omega⟩
      have hset :
          J.filter (fun j : Fin Z.card => j.val < kv + 1) =
            if j₀ ∈ J then insert j₀ (J.filter fun j => j.val < kv)
            else J.filter fun j => j.val < kv := by
        split_ifs with hj₀
        · ext j
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · intro ⟨hj, hlt⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
            · exact Or.inr ⟨hj, h1⟩
            · exact Or.inl (Fin.ext (show j.val = j₀.val from h2))
          · rintro (rfl | ⟨hj, hlt⟩)
            · exact ⟨hj₀, Nat.lt_succ_self _⟩
            · exact ⟨hj, by omega⟩
        · ext j
          simp only [Finset.mem_filter]
          constructor
          · intro ⟨hj, hlt⟩
            refine ⟨hj, ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
            · exact h1
            · exfalso
              exact hj₀ (Fin.ext (show j.val = j₀.val from h2) ▸ hj)
          · intro ⟨hj, hlt⟩
            exact ⟨hj, by omega⟩
      rw [hset]
      split_ifs with hj₀
      · have hnotmem : j₀ ∉ J.filter (fun j : Fin Z.card => j.val < kv) := by
          simp [j₀]
        rw [Finset.card_insert_of_notMem hnotmem, pow_succ, ← mul_assoc, hprev]
        have hneq : sgn ⟨kv, by omega⟩ ≠ sgn ⟨kv + 1, by omega⟩ :=
          (Finset.mem_filter.mp hj₀).2
        rcases hsgn_pm ⟨kv, by omega⟩ with h1 | h1 <;>
          rcases hsgn_pm ⟨kv + 1, by omega⟩ with h2 | h2 <;>
          simp [h1, h2] at hneq ⊢
      · rw [hprev]
        have heq : sgn ⟨kv, by omega⟩ = sgn ⟨kv + 1, by omega⟩ := by
          by_contra hneq
          exact hj₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩)
        exact heq
  have hPh_pos_on_Ik (k : Fin (Z.card + 1)) (y : ℝ)
      (hy1 : ep ⟨k.val, by omega⟩ < y) (hy2 : y < ep ⟨k.val + 1, by omega⟩) :
      0 < P y * h y := by
    have hdisj :
        Disjoint (J.filter fun j => j.val < k.val) (J.filter fun j => k.val ≤ j.val) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hun :
        (J.filter fun j => j.val < k.val) ∪ (J.filter fun j => k.val ≤ j.val) = J := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
      · intro hj
        rcases lt_or_ge j.val k.val with hlt | hge
        · exact Or.inl ⟨hj, hlt⟩
        · exact Or.inr ⟨hj, hge⟩
    have hsplit : J.card =
        (J.filter fun j => j.val < k.val).card + (J.filter fun j => k.val ≤ j.val).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hun]
    have hPeq : P y = sgn k * ((-1 : ℝ) ^ (J.filter fun j => k.val ≤ j.val).card *
        ∏ j ∈ J, (y - z j)) := by
      dsimp only [P]
      rw [hsplit, pow_add, ← mul_assoc, hparity k, mul_assoc]
    rw [hPeq, show sgn k * ((-1 : ℝ) ^ (J.filter fun j => k.val ≤ j.val).card *
        ∏ j ∈ J, (y - z j)) * h y =
        (sgn k * h y) * ((-1 : ℝ) ^ (J.filter fun j => k.val ≤ j.val).card *
          ∏ j ∈ J, (y - z j)) by ring]
    refine mul_pos (hsgn_interval k y hy1 hy2) (sign_prod_sub_eq z z.strictMono J k y ?_ ?_)
    · intro j hj
      have hle : z j ≤ ep ⟨k.val, by omega⟩ := by
        have h1 : ep ⟨j.val + 1, by omega⟩ = z j := by
          simp [ep, show j.val + 1 ≤ Z.card by omega]
        rw [← h1]
        exact hep_strict.monotone (show (⟨j.val + 1, by omega⟩ : Fin (Z.card + 2)) ≤ ⟨k.val, _⟩ by
          change j.val + 1 ≤ k.val; omega)
      exact hle.trans_lt hy1
    · intro j hj
      have hle : ep ⟨k.val + 1, by omega⟩ ≤ z j := by
        have h1 : ep ⟨j.val + 1, by omega⟩ = z j := by
          simp [ep, show j.val + 1 ≤ Z.card by omega]
        rw [← h1]
        exact hep_strict.monotone
          (show (⟨k.val + 1, by omega⟩ : Fin (Z.card + 2)) ≤ ⟨j.val + 1, by omega⟩ by
            change k.val + 1 ≤ j.val + 1; omega)
      exact hy2.trans_le hle
  have hPh_cont : Continuous (fun y => P y * h y) := by
    have hP_cont : Continuous P := by
      dsimp only [P]
      refine continuous_const.mul (continuous_finsetProd _ fun j _ =>
        continuous_id.sub continuous_const)
    exact hP_cont.mul hh_cont
  have hPh_nonneg_open (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : 0 ≤ P y * h y := by
    by_cases h0 : h y = 0
    · simp [h0]
    · have hex : ∃ k : Fin (Z.card + 1),
          ep ⟨k.val, by omega⟩ < y ∧ y < ep ⟨k.val + 1, by omega⟩ := by
        have hlt_top : y < ep ⟨Z.card + 1, by omega⟩ := by
          have : ep ⟨Z.card + 1, by omega⟩ = 1 := by simp [ep]
          rw [this]; exact hy.2
        have hex_ge : ∃ r : Fin (Z.card + 2), y < ep r := ⟨⟨Z.card + 1, by omega⟩, hlt_top⟩
        let Sge : Finset (Fin (Z.card + 2)) := Finset.univ.filter fun r => y < ep r
        have hSge_ne : Sge.Nonempty := by
          obtain ⟨r, hr⟩ := hex_ge
          exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
        let r₀ := Sge.min' hSge_ne
        have hr₀_gt : y < ep r₀ := (Finset.mem_filter.mp (Finset.min'_mem Sge hSge_ne)).2
        have hr₀_pos : 0 < r₀.val := by
          by_contra h0'
          have hval : r₀ = (0 : Fin (Z.card + 2)) := Fin.ext (by
            change r₀.val = 0; omega)
          rw [hval] at hr₀_gt
          have hep0 : ep (0 : Fin (Z.card + 2)) = 0 := by simp [ep]
          rw [hep0] at hr₀_gt
          linarith [hy.1]
        refine ⟨⟨r₀.val - 1, by omega⟩, ?_, ?_⟩
        · have hnotlt : ¬ y < ep ⟨r₀.val - 1, by omega⟩ := by
            intro hlt
            have hmem : (⟨r₀.val - 1, by omega⟩ : Fin (Z.card + 2)) ∈ Sge :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
            have hle := Finset.min'_le Sge _ hmem
            have : r₀.val ≤ r₀.val - 1 := hle
            omega
          have hle : ep ⟨r₀.val - 1, by omega⟩ ≤ y := le_of_not_gt hnotlt
          refine lt_of_le_of_ne hle ?_
          intro heq
          have hr1 : r₀.val - 1 ≠ 0 := by
            intro hzr
            have hep0 : ep ⟨r₀.val - 1, by omega⟩ = 0 := by simp [ep, hzr]
            linarith [hy.1]
          have hr2 : r₀.val - 1 ≤ Z.card := by omega
          have heq' : z ⟨r₀.val - 1 - 1, by omega⟩ = y := by
            simpa [ep, hr1, hr2] using heq
          have hyZ : y ∈ Z := by
            rw [← heq']
            exact Finset.orderEmbOfFin_mem Z rfl _
          exact h0 (hZfin.mem_toFinset.mp hyZ).2
        · convert hr₀_gt using 2
          ext
          dsimp only
          omega
      obtain ⟨k, hk1, hk2⟩ := hex
      exact (hPh_pos_on_Ik k y hk1 hk2).le
  have hPh_nonneg (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : 0 ≤ P y * h y := by
    by_cases hy0 : y = 0
    · subst hy0
      have hlim : Tendsto (fun t : ℝ => P t * h t) (𝓝[>] 0) (𝓝 (P 0 * h 0)) :=
        hPh_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      apply ge_of_tendsto hlim
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
      exact hPh_nonneg_open t ht
    · by_cases hy1 : y = 1
      · subst hy1
        have hlim : Tendsto (fun t : ℝ => P t * h t) (𝓝[<] 1) (𝓝 (P 1 * h 1)) :=
          hPh_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        apply ge_of_tendsto hlim
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht
        exact hPh_nonneg_open t ht
      · exact hPh_nonneg_open y ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0), lt_of_le_of_ne hy.2 hy1⟩
  have hPh_int_pos : 0 < ∫ y in (0 : ℝ)..1, P y * h y := by
    apply intervalIntegral.integral_pos (by norm_num) hPh_cont.continuousOn
      (fun y hy => hPh_nonneg y ⟨hy.1.le, hy.2⟩)
    refine ⟨mid 0, ?_,
      hPh_pos_on_Ik 0 _ (hmid_mem 0).1 (hmid_mem 0).2⟩
    have hm := hmid_mem 0
    simp only [Fin.val_zero, zero_add] at hm
    have hep0 : ep ⟨0, by omega⟩ = 0 := by simp [ep]
    have hep1 : ep ⟨1, by omega⟩ ≤ 1 := by
      have := hep_strict.monotone
        (show (⟨1, by omega⟩ : Fin (Z.card + 2)) ≤ ⟨Z.card + 1, by omega⟩ by
          change 1 ≤ Z.card + 1; omega)
      simpa [ep] using this
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hPh_int_zero : (∫ y in (0 : ℝ)..1, P y * h y) = 0 := by
    obtain ⟨q, hq⟩ := exists_poly_coeffs_prod_sub J z
    have hfun : (fun y : ℝ => P y * h y) =
        fun y => ∑ r ∈ range (J.card + 1),
          (sgn 0 * (-1 : ℝ) ^ J.card * q r) * (y ^ r * h y) := by
      funext y
      calc
        P y * h y =
            ((sgn 0 * (-1 : ℝ) ^ J.card) * (∑ r ∈ range (J.card + 1), q r * y ^ r)) * h y := by
          dsimp only [P]
          rw [hq y]
        _ = (∑ r ∈ range (J.card + 1), (sgn 0 * (-1 : ℝ) ^ J.card) * (q r * y ^ r)) * h y := by
          congr 1
          rw [Finset.mul_sum]
        _ = ∑ r ∈ range (J.card + 1), (sgn 0 * (-1 : ℝ) ^ J.card) * (q r * y ^ r) * h y := by
          rw [Finset.sum_mul]
        _ = ∑ r ∈ range (J.card + 1), (sgn 0 * (-1 : ℝ) ^ J.card * q r) * (y ^ r * h y) := by
          apply Finset.sum_congr rfl
          intro r _
          ring
    rw [hfun, intervalIntegral.integral_finsetSum
      (f := fun r y => (sgn 0 * (-1 : ℝ) ^ J.card * q r) * (y ^ r * h y))
      (fun r _ =>
        (continuous_const.mul ((continuous_id.pow r).mul hh_cont)).intervalIntegrable 0 1)]
    apply Finset.sum_eq_zero
    intro r hr
    have hJle : J.card ≤ Z.card := by
      simpa using Finset.card_le_card (Finset.filter_subset _ (Finset.univ : Finset (Fin Z.card)))
    have hrm : r < m := by rw [Finset.mem_range] at hr; omega
    rw [intervalIntegral.integral_const_mul, hh_mom r hrm, mul_zero]
  linarith

private theorem sum_atomicMass_mul {m : ℕ} (w a : Fin m → ℝ) (U : Finset ℝ)
    (hU : ∀ j, a j ∈ U) (f : ℝ → ℝ) :
    ∑ s ∈ U, atomicMass w a s * f s = ∑ j : Fin m, w j * f (a j) := by
  unfold atomicMass
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_ite_eq, ite_eq_left (hU j)]

theorem atomic_dfe_identified_at_2k_moments {k k₁ k₂ : ℕ} (hk₁ : k₁ ≤ k) (hk₂ : k₂ ≤ k)
    (w₁ a₁ : Fin k₁ → ℝ) (w₂ a₂ : Fin k₂ → ℝ)
    (hmom : ∀ r < 2 * k,
      (∑ j : Fin k₁, w₁ j * truncExpMoment (a₁ j) r) =
        ∑ j : Fin k₂, w₂ j * truncExpMoment (a₂ j) r) :
    ∀ s : ℝ, atomicMass w₁ a₁ s = atomicMass w₂ a₂ s := by
  classical
  let U : Finset ℝ := (Finset.univ.image a₁) ∪ (Finset.univ.image a₂)
  have hU₁ (j : Fin k₁) : a₁ j ∈ U :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hU₂ (j : Fin k₂) : a₂ j ∈ U :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hUcard : U.card ≤ 2 * k := by
    calc
      U.card ≤ (Finset.univ.image a₁).card + (Finset.univ.image a₂).card :=
        Finset.card_union_le _ _
      _ ≤ k₁ + k₂ := add_le_add
        ((Finset.card_image_le).trans (by simp))
        ((Finset.card_image_le).trans (by simp))
      _ ≤ 2 * k := by omega
  let e : Fin U.card ≃ U := U.equivFin.symm
  let c : Fin U.card → ℝ := fun i => atomicMass w₁ a₁ (e i).val - atomicMass w₂ a₂ (e i).val
  let a : Fin U.card → ℝ := fun i => (e i).val
  have ha_inj : Function.Injective a := Subtype.val_injective.comp e.injective
  have hc_zero : c = 0 := by
    apply truncExp_moments_unique_of_atoms c a ha_inj
    intro r hr
    have hr2k : r < 2 * k := lt_of_lt_of_le hr hUcard
    have hsum :
        (∑ i : Fin U.card, c i * truncExpMoment (a i) r) =
          ∑ s ∈ U, (atomicMass w₁ a₁ s - atomicMass w₂ a₂ s) * truncExpMoment s r := by
      rw [← Finset.sum_attach U (fun s =>
        (atomicMass w₁ a₁ s - atomicMass w₂ a₂ s) * truncExpMoment s r)]
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    rw [hsum]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [sum_atomicMass_mul w₁ a₁ U hU₁, sum_atomicMass_mul w₂ a₂ U hU₂, hmom r hr2k, sub_self]
  intro s
  by_cases hs : s ∈ U
  · let i : Fin U.card := e.symm ⟨s, hs⟩
    have hi : (e i).val = s := by simp [i]
    have h0 := congrFun hc_zero i
    dsimp [c] at h0
    rw [hi] at h0
    linarith
  · have h1 : atomicMass w₁ a₁ s = 0 := by
      unfold atomicMass
      exact Finset.sum_eq_zero fun j _ => by
        have hne : a₁ j ≠ s := fun heq => hs (heq ▸ hU₁ j)
        simp [hne]
    have h2 : atomicMass w₂ a₂ s = 0 := by
      unfold atomicMass
      exact Finset.sum_eq_zero fun j _ => by
        have hne : a₂ j ≠ s := fun heq => hs (heq ▸ hU₂ j)
        simp [hne]
    rw [h1, h2]

theorem atomic_dfe_sfs_identified_at_2k {k k₁ k₂ n : ℕ} (hk₁ : k₁ ≤ k) (hk₂ : k₂ ≤ k)
    (hn : 2 * k ≤ n) (w₁ a₁ : Fin k₁ → ℝ) (w₂ a₂ : Fin k₂ → ℝ)
    (hsum : ∑ j, w₁ j = ∑ j, w₂ j)
    (hsfs : ∀ i, 1 ≤ i → i < n → atomicDfeSfs w₁ a₁ n i = atomicDfeSfs w₂ a₂ n i) :
    ∀ s : ℝ, atomicMass w₁ a₁ s = atomicMass w₂ a₂ s := by
  let M (r : ℕ) : ℝ :=
    (∑ j : Fin k₁, w₁ j * truncExpMoment (a₁ j) r) -
      (∑ j : Fin k₂, w₂ j * truncExpMoment (a₂ j) r)
  have hM_lin (r : ℕ) (hr : 1 ≤ r) (hrn : r < n) :
      (∑ t ∈ Icc 1 (n - 1), genicPrfMomentCoeff n r t * M t) = 0 := by
    have hdiff := sub_eq_zero.mpr (hsfs r hr hrn)
    unfold atomicDfeSfs at hdiff
    simp_rw [genicPrfBin_in_span_truncExpMoments _ hr hrn, Finset.mul_sum] at hdiff
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)] at hdiff
    have hrew :
        (∑ t ∈ Icc 1 (n - 1), genicPrfMomentCoeff n r t * M t) =
          (∑ t ∈ Icc 1 (n - 1), ∑ j : Fin k₁,
            w₁ j * (genicPrfMomentCoeff n r t * truncExpMoment (a₁ j) t)) -
          (∑ t ∈ Icc 1 (n - 1), ∑ j : Fin k₂,
            w₂ j * (genicPrfMomentCoeff n r t * truncExpMoment (a₂ j) t)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro t _
      dsimp [M]
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;>
      · apply Finset.sum_congr rfl
        intro j _
        ring
    rw [hrew, hdiff]
  have hM_pos (d : ℕ) : ∀ r, 1 ≤ r → r < n → n - 1 - r ≤ d → M r = 0 := by
    induction d with
    | zero =>
      intro r hr hrn hd
      have hlin := hM_lin r hr hrn
      have hsingle :
          (∑ t ∈ Icc 1 (n - 1), genicPrfMomentCoeff n r t * M t) =
            genicPrfMomentCoeff n r r * M r := by
        rw [Finset.sum_eq_single r]
        · intro t ht htne
          rw [Finset.mem_Icc] at ht
          have h0 : genicPrfMomentCoeff n r t = 0 := by
            unfold genicPrfMomentCoeff
            rw [ite_eq_right (by omega)]
          rw [h0, zero_mul]
        · intro hnot
          exfalso
          exact hnot (Finset.mem_Icc.mpr ⟨hr, by omega⟩)
      rw [hsingle] at hlin
      have hcoef_ne : genicPrfMomentCoeff n r r ≠ 0 := by
        unfold genicPrfMomentCoeff
        rw [ite_eq_left ⟨le_rfl, hrn⟩, Nat.sub_self, Nat.choose_zero_right, pow_zero]
        have hc : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn.le
        have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
        positivity
      exact (mul_eq_zero.mp hlin).resolve_left hcoef_ne
    | succ d ih =>
      intro r hr hrn hd
      by_cases hle : n - 1 - r ≤ d
      · exact ih r hr hrn hle
      · have hlin := hM_lin r hr hrn
        have hsingle :
            (∑ t ∈ Icc 1 (n - 1), genicPrfMomentCoeff n r t * M t) =
              genicPrfMomentCoeff n r r * M r := by
          rw [Finset.sum_eq_single r]
          · intro t ht htne
            rw [Finset.mem_Icc] at ht
            rcases lt_or_gt_of_ne htne with hlt | hgt
            · have h0 : genicPrfMomentCoeff n r t = 0 := by
                unfold genicPrfMomentCoeff
                rw [ite_eq_right (by omega)]
              rw [h0, zero_mul]
            · rw [ih t (by omega) (by omega) (by omega), mul_zero]
          · intro hnot
            exfalso
            exact hnot (Finset.mem_Icc.mpr ⟨hr, by omega⟩)
        rw [hsingle] at hlin
        have hcoef_ne : genicPrfMomentCoeff n r r ≠ 0 := by
          unfold genicPrfMomentCoeff
          rw [ite_eq_left ⟨le_rfl, hrn⟩, Nat.sub_self, Nat.choose_zero_right, pow_zero]
          have hc : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn.le
          have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
          positivity
        exact (mul_eq_zero.mp hlin).resolve_left hcoef_ne
  apply atomic_dfe_identified_at_2k_moments hk₁ hk₂ w₁ a₁ w₂ a₂
  intro r hr
  by_cases hr0 : r = 0
  · subst hr0
    simp_rw [truncExpMoment_zero, mul_one]
    exact hsum
  · exact sub_eq_zero.mp (hM_pos (n - 1 - r) r (by omega) (by omega) le_rfl)

/-- Source: wakeley2009, sec. 3.2. -/
theorem neutral_shared_history_proportional {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hint : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Ioi 0))
    (θ₁ θ₂ : ℝ≥0) {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    (θ₂ : ℝ) * (∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n ν θ₁) =
      (θ₁ : ℝ) * (∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n ν θ₂) := by
  rw [variableSizeMarkedLaw_sfs_mean_clockLaplace hν hint hi hin θ₁,
    variableSizeMarkedLaw_sfs_mean_clockLaplace hν hint hi hin θ₂]
  ring

noncomputable def fourSampleDfeContrast (a : ℝ) : ℝ :=
  genicPrfBin a 4 1 - 4 * genicPrfBin a 4 2 + 3 * genicPrfBin a 4 3

theorem fourSampleDfeContrast_zero : fourSampleDfeContrast 0 = 0 := by
  unfold fourSampleDfeContrast
  rw [genicPrfBin_zero (n := 4) (i := 1) (by decide) (by decide),
    genicPrfBin_zero (n := 4) (i := 2) (by decide) (by decide),
    genicPrfBin_zero (n := 4) (i := 3) (by decide) (by decide)]
  norm_num

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem fourSampleDfeContrast_eq_integral {a : ℝ} (ha : a ≠ 0) :
    fourSampleDfeContrast a =
      (a ^ 3 / (192 * Real.sinh (a / 2))) *
        ∫ t in (-1 : ℝ)..1, (1 + t) * (1 - t ^ 2) ^ 2 * Real.exp ((a / 2) * t) := by
  let z : ℝ := a / 2
  have hz : z ≠ 0 := div_ne_zero ha (by norm_num)
  have h2sinh : Real.exp z - Real.exp (-z) = 2 * Real.sinh z := by
    rw [Real.sinh_eq]
    ring
  have hsinh : Real.sinh z ≠ 0 := by
    intro h0
    have heq : Real.exp z = Real.exp (-z) := by linarith
    have : z = -z := Real.exp_injective heq
    exact hz (by linarith)
  have hd : 1 - Real.exp (-a) ≠ 0 := one_sub_exp_ne_zero (neg_ne_zero.mpr ha)
  have hcomb :
      fourSampleDfeContrast a =
        ∫ x in (0 : ℝ)..1, (40 * x ^ 2 - 32 * x + 4) * prfKernelWeight a x := by
    have hb1 : genicPrfBin a 4 1 = 4 * ∫ x in (0 : ℝ)..1, (1 - x) ^ 2 * prfKernelWeight a x := by
      unfold genicPrfBin
      norm_num only [Nat.choose, Nat.reduceSub, Nat.cast_ofNat, pow_zero, one_mul]
      rfl
    have hb2 :
        genicPrfBin a 4 2 = 6 * ∫ x in (0 : ℝ)..1, x * (1 - x) * prfKernelWeight a x := by
      unfold genicPrfBin
      norm_num only [Nat.choose, Nat.reduceSub, Nat.cast_ofNat, pow_one]
      rfl
    have hb3 : genicPrfBin a 4 3 = 4 * ∫ x in (0 : ℝ)..1, x ^ 2 * prfKernelWeight a x := by
      unfold genicPrfBin
      norm_num only [Nat.choose, Nat.reduceSub, Nat.cast_ofNat, pow_zero, mul_one]
      rfl
    have h1 : IntervalIntegrable (fun x : ℝ => 4 * ((1 - x) ^ 2 * prfKernelWeight a x))
        volume 0 1 :=
      (continuous_const.mul (((continuous_const.sub continuous_id).pow 2).mul
        (continuous_prfKernelWeight a))).intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun x : ℝ => 24 * (x * (1 - x) * prfKernelWeight a x))
        volume 0 1 :=
      (continuous_const.mul ((continuous_id.mul (continuous_const.sub continuous_id)).mul
        (continuous_prfKernelWeight a))).intervalIntegrable 0 1
    have h3 : IntervalIntegrable (fun x : ℝ => 12 * (x ^ 2 * prfKernelWeight a x))
        volume 0 1 :=
      (continuous_const.mul ((continuous_id.pow 2).mul
        (continuous_prfKernelWeight a))).intervalIntegrable 0 1
    unfold fourSampleDfeContrast
    rw [hb1, hb2, hb3, ← mul_assoc, ← mul_assoc]
    norm_num
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1 h2,
      ← intervalIntegral.integral_add (h1.sub h2) h3]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    ring
  have hsub :
      (∫ x in (0 : ℝ)..1, (40 * x ^ 2 - 32 * x + 4) * prfKernelWeight a x) =
        (1 / (2 * Real.sinh z)) *
          ∫ t in (-1 : ℝ)..1, (5 * t ^ 2 + 2 * t - 1) * (Real.exp z - Real.exp (z * t)) := by
    let F : ℝ → ℝ := fun x => (40 * x ^ 2 - 32 * x + 4) * prfKernelWeight a x
    have hF : (∫ x in (0 : ℝ)..1, F x) =
        (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, F ((1 / 2) * t + 1 / 2) := by
      have hcomp :
          (∫ t in (-1 : ℝ)..1, F ((1 / 2) * t + 1 / 2)) =
            (1 / 2 : ℝ)⁻¹ • ∫ x in (0 : ℝ)..1, F x := by
        rw [intervalIntegral.integral_comp_mul_add F (show (1 / 2 : ℝ) ≠ 0 by norm_num)]
        norm_num
      rw [hcomp, smul_eq_mul]
      ring
    rw [hF, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [F, prfKernelWeight]
    rw [ite_eq_right ha]
    have hw :
        (1 - Real.exp (-a * (1 - (1 / 2 * t + 1 / 2)))) / (1 - Real.exp (-a)) =
          (Real.exp z - Real.exp (z * t)) / (2 * Real.sinh z) := by
      rw [← h2sinh, div_eq_div_iff hd (by rw [h2sinh]; exact mul_ne_zero (by norm_num) hsinh)]
      have he1 : Real.exp z * Real.exp (-a) = Real.exp (-z) := by
        rw [← Real.exp_add]; congr 1; dsimp [z]; ring
      have he2 : Real.exp z * Real.exp (-a * (1 - (1 / 2 * t + 1 / 2))) = Real.exp (z * t) := by
        rw [← Real.exp_add]; congr 1; dsimp [z]; ring
      have hez : Real.exp z ≠ 0 := (Real.exp_pos z).ne'
      apply mul_left_cancel₀ hez
      calc
        Real.exp z * ((1 - Real.exp (-a * (1 - (1 / 2 * t + 1 / 2)))) *
            (Real.exp z - Real.exp (-z)))
            = (Real.exp z - Real.exp z * Real.exp (-a * (1 - (1 / 2 * t + 1 / 2)))) *
                (Real.exp z - Real.exp (-z)) := by ring
        _ = (Real.exp z - Real.exp (z * t)) * (Real.exp z - Real.exp z * Real.exp (-a)) := by
              rw [he1, he2]
        _ = Real.exp z * ((Real.exp z - Real.exp (z * t)) * (1 - Real.exp (-a))) := by ring
    rw [hw]
    ring
  let H : ℝ → ℝ := fun t => (1 + t) * (1 - t ^ 2) ^ 2
  let H1 : ℝ → ℝ := fun t => 5 * t ^ 4 + 4 * t ^ 3 - 6 * t ^ 2 - 4 * t + 1
  let H2 : ℝ → ℝ := fun t => 20 * t ^ 3 + 12 * t ^ 2 - 12 * t - 4
  let H3 : ℝ → ℝ := fun t => 60 * t ^ 2 + 24 * t - 12
  have hH_d (t : ℝ) : HasDerivAt H (H1 t) t := by
    have hi := hasDerivAt_id' t
    have h1 := hi.const_add (1 : ℝ)
    have h2 := ((hasDerivAt_const t (1 : ℝ)).sub (hi.pow 2)).pow 2
    convert h1.mul h2 using 1
    dsimp [H1]
    ring
  have hH1_d (t : ℝ) : HasDerivAt H1 (H2 t) t := by
    have hi := hasDerivAt_id' t
    convert (((((hi.pow 4).const_mul 5).add ((hi.pow 3).const_mul 4)).sub
      ((hi.pow 2).const_mul 6)).sub (hi.const_mul 4)).add_const 1 using 1
    dsimp [H2]
    ring
  have hH2_d (t : ℝ) : HasDerivAt H2 (H3 t) t := by
    have hi := hasDerivAt_id' t
    convert ((((hi.pow 3).const_mul 20).add ((hi.pow 2).const_mul 12)).sub
      (hi.const_mul 12)).sub_const 4 using 1
    dsimp [H3]
    ring
  have hexp_d (t : ℝ) : HasDerivAt (fun s => Real.exp (z * s)) (z * Real.exp (z * t)) t := by
    convert ((hasDerivAt_id' t).const_mul z).exp using 1
    ring
  have hE_d (t : ℝ) :
      HasDerivAt (fun s => Real.exp z - Real.exp (z * s)) (-z * Real.exp (z * t)) t := by
    convert (hasDerivAt_const t (Real.exp z)).sub (hexp_d t) using 1
    ring
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun s => Real.exp z - Real.exp (z * s)) (v := H2)
    (u' := fun s => -z * Real.exp (z * s)) (v' := H3) (a := (-1 : ℝ)) (b := 1)
    (by fun_prop) (by dsimp [H2]; fun_prop)
    (fun t _ => hE_d t) (fun t _ => hH2_d t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by dsimp [H3]; fun_prop) _ _)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun s => Real.exp (z * s)) (v := H1)
    (u' := fun s => z * Real.exp (z * s)) (v' := H2) (a := (-1 : ℝ)) (b := 1)
    (by fun_prop) (by dsimp [H1]; fun_prop)
    (fun t _ => hexp_d t) (fun t _ => hH1_d t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by dsimp [H2]; fun_prop) _ _)
  have hibp3 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun s => Real.exp (z * s)) (v := H)
    (u' := fun s => z * Real.exp (z * s)) (v' := H1) (a := (-1 : ℝ)) (b := 1)
    (by fun_prop) (by dsimp [H]; fun_prop)
    (fun t _ => hexp_d t) (fun t _ => hH_d t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by dsimp [H1]; fun_prop) _ _)
  norm_num [H, H1, H2] at hibp1 hibp2 hibp3
  have hstep1 :
      (∫ t in (-1 : ℝ)..1, (Real.exp z - Real.exp (z * t)) * H3 t) =
        z * ∫ t in (-1 : ℝ)..1, Real.exp (z * t) * H2 t := by
    rw [hibp1, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [H2]
    ring
  have hstep2 :
      (∫ t in (-1 : ℝ)..1, Real.exp (z * t) * H2 t) =
        -z * ∫ t in (-1 : ℝ)..1, Real.exp (z * t) * H1 t := by
    rw [hibp2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [H1]
    ring
  have hstep3 :
      (∫ t in (-1 : ℝ)..1, Real.exp (z * t) * H1 t) =
        -z * ∫ t in (-1 : ℝ)..1, Real.exp (z * t) * H t := by
    rw [hibp3, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [H]
    ring
  have hmain :
      (∫ t in (-1 : ℝ)..1, (5 * t ^ 2 + 2 * t - 1) * (Real.exp z - Real.exp (z * t))) =
        (z ^ 3 / 12) * ∫ t in (-1 : ℝ)..1, H t * Real.exp (z * t) := by
    have h12 :
        (∫ t in (-1 : ℝ)..1, (5 * t ^ 2 + 2 * t - 1) * (Real.exp z - Real.exp (z * t))) =
          (1 / 12 : ℝ) * ∫ t in (-1 : ℝ)..1, (Real.exp z - Real.exp (z * t)) * H3 t := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp [H3]
      ring
    rw [h12, hstep1, hstep2, hstep3]
    have hcomm :
        (∫ t in (-1 : ℝ)..1, Real.exp (z * t) * H t) =
          ∫ t in (-1 : ℝ)..1, H t * Real.exp (z * t) := by
      apply intervalIntegral.integral_congr
      intro t _
      ring
    rw [hcomm]
    ring
  rw [hcomb, hsub, hmain]
  dsimp only [z, H]
  ring

theorem fourSampleDfeContrast_pos_of_ne_zero {a : ℝ} (ha : a ≠ 0) :
    0 < fourSampleDfeContrast a := by
  rw [fourSampleDfeContrast_eq_integral ha]
  have hpref : 0 < a ^ 3 / (192 * Real.sinh (a / 2)) := by
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · have h1 : a ^ 3 < 0 := Odd.pow_neg (by decide) hneg
      have hsh : Real.sinh (a / 2) < 0 := by
        rw [Real.sinh_eq]
        have hex : Real.exp (a / 2) < Real.exp (-(a / 2)) := Real.exp_lt_exp.mpr (by linarith)
        linarith
      have h2 : 192 * Real.sinh (a / 2) < 0 := mul_neg_of_pos_of_neg (by norm_num) hsh
      exact div_pos_of_neg_of_neg h1 h2
    · have h1 : 0 < a ^ 3 := pow_pos hpos 3
      have hsh : 0 < Real.sinh (a / 2) := by
        rw [Real.sinh_eq]
        have hex : Real.exp (-(a / 2)) < Real.exp (a / 2) := Real.exp_lt_exp.mpr (by linarith)
        linarith
      have h2 : 0 < 192 * Real.sinh (a / 2) := mul_pos (by norm_num) hsh
      exact div_pos h1 h2
  have hint : 0 < ∫ t in (-1 : ℝ)..1, (1 + t) * (1 - t ^ 2) ^ 2 * Real.exp ((a / 2) * t) := by
    apply intervalIntegral.integral_pos (by norm_num) (Continuous.continuousOn (by fun_prop))
    · intro t ht
      have h1 : 0 ≤ 1 + t := by linarith [ht.1]
      have h2 : 0 ≤ (1 - t ^ 2) ^ 2 := sq_nonneg _
      have h3 : 0 ≤ Real.exp ((a / 2) * t) := (Real.exp_pos _).le
      positivity
    · refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
      norm_num
  exact mul_pos hpref hint

theorem constant_size_four_sample_dfe_separator {ι : Type*} [Fintype ι]
    (w a : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (hnon : ∃ j, 0 < w j ∧ a j ≠ 0) :
    0 < ∑ j, w j * fourSampleDfeContrast (a j) := by
  obtain ⟨j₀, hw₀, ha₀⟩ := hnon
  refine Finset.sum_pos' (fun j _ => ?_) ⟨j₀, Finset.mem_univ _,
    mul_pos hw₀ (fourSampleDfeContrast_pos_of_ne_zero ha₀)⟩
  by_cases haj : a j = 0
  · rw [haj, fourSampleDfeContrast_zero, mul_zero]
  · exact mul_nonneg (hw j) (fourSampleDfeContrast_pos_of_ne_zero haj).le

noncomputable def clockLaplaceFn (f : ℝ → ℝ) (lam : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), Real.exp (-lam * u) * f u

noncomputable def doubletonNestedIntegral (f : ℝ → ℝ) (α β : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ),
    f u * Real.exp (α * u) * (∫ w in Ioi u, f w * Real.exp (-β * w))

noncomputable def doubletonFirstOrderForm (f : ℝ → ℝ) : ℝ :=
  clockLaplaceFn f 3 * doubletonNestedIntegral f 2 3 +
    clockLaplaceFn f 1 *
      ((1 / 5 : ℝ) * doubletonNestedIntegral f (-2) 1 -
        (6 / 5 : ℝ) * doubletonNestedIntegral f 3 6)

noncomputable def doubletonReversalHistory (u : ℝ) : ℝ :=
  if u < -Real.log (99 / 100) then 10000
  else if u < -Real.log (1 / 3) then 1
  else 20

private theorem integrableOn_exp_neg_mul_Ioi {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    IntegrableOn (fun w : ℝ => Real.exp (-β * w)) (Ioi a) := by
  have h0 : IntegrableOn (fun u : ℝ => Real.exp (-β * u)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos hβ) 0
  have hshift : IntegrableOn (fun w : ℝ => Real.exp (-β * a) * Real.exp (-β * (w - a))) (Ioi a) :=
    (integrableOn_shift_Ioi (δ := a) h0).const_mul (Real.exp (-β * a))
  refine hshift.congr_fun (fun w _ => ?_) measurableSet_Ioi
  dsimp only
  rw [← Real.exp_add]
  congr 1
  ring

private theorem integral_exp_neg_mul_Ioi {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    (∫ w in Ioi a, Real.exp (-β * w)) = Real.exp (-β * a) / β := by
  have hcongr :
      (∫ w in Ioi a, Real.exp (-β * w)) =
        ∫ w in Ioi a, Real.exp (-β * a) * Real.exp (-β * (w - a)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hcongr, integral_const_mul, setIntegral_shift_Ioi a (fun u => Real.exp (-β * u)),
    integral_exp_mul_Ioi (neg_neg_of_pos hβ)]
  simp only [mul_zero, Real.exp_zero]
  field_simp [hβ.ne']

private theorem integral_exp_mul_Ioc {k : ℝ} (hk : k ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    (∫ u in Ioc a b, Real.exp (k * u)) = (Real.exp (k * b) - Real.exp (k * a)) / k := by
  rw [← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_mul_left Real.exp hk, integral_exp]
  simp only [smul_eq_mul]
  field_simp [hk]

theorem doubletonFirstOrderForm_const_one :
    doubletonFirstOrderForm (fun _ => 1) = 1 / 9 := by
  have hF (lam : ℝ) (hl : 0 < lam) : clockLaplaceFn (fun _ => 1) lam = 1 / lam := by
    unfold clockLaplaceFn
    simp only [mul_one, integral_exp_neg_mul_Ioi hl 0, mul_zero, Real.exp_zero]
  have hI (α β : ℝ) (hβ : 0 < β) (hαβ : α < β) :
      doubletonNestedIntegral (fun _ => 1) α β = 1 / (β * (β - α)) := by
    unfold doubletonNestedIntegral
    have hinner (u : ℝ) : (∫ w in Ioi u, (1 : ℝ) * Real.exp (-β * w)) = Real.exp (-β * u) / β := by
      simp only [one_mul, integral_exp_neg_mul_Ioi hβ u]
    simp_rw [hinner, one_mul]
    have hfun : (fun u : ℝ => Real.exp (α * u) * (Real.exp (-β * u) / β)) =
        fun u => (1 / β) * Real.exp (-(β - α) * u) := by
      funext u
      rw [mul_div_assoc', ← Real.exp_add]
      have : α * u + -β * u = -(β - α) * u := by ring
      rw [this]
      ring
    rw [hfun, integral_const_mul, integral_exp_neg_mul_Ioi (sub_pos.mpr hαβ) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp [hβ.ne', (sub_pos.mpr hαβ).ne']
  unfold doubletonFirstOrderForm
  rw [hF 3 (by norm_num), hF 1 (by norm_num),
    hI 2 3 (by norm_num) (by norm_num),
    hI (-2) 1 (by norm_num) (by norm_num),
    hI 3 6 (by norm_num) (by norm_num)]
  norm_num

private noncomputable def threeEpochStep (t₁ t₂ c₀ c₁ c₂ u : ℝ) : ℝ :=
  if u < t₁ then c₀ else if u < t₂ then c₁ else c₂

private theorem integrableOn_threeEpochStep_exp {t₁ t₂ c₀ c₁ c₂ γ : ℝ}
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (hγ : 0 < γ) (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun w : ℝ => threeEpochStep t₁ t₂ c₀ c₁ c₂ w * Real.exp (-γ * w)) (Ioi a) := by
  have _ := ht₁
  have _ := ht₁₂
  have _ := ha
  have hmeas : Measurable (threeEpochStep t₁ t₂ c₀ c₁ c₂) := by
    unfold threeEpochStep
    exact measurable_const.ite measurableSet_Iio
      (measurable_const.ite measurableSet_Iio measurable_const)
  let B : ℝ := max (|c₀|) (max (|c₁|) (|c₂|))
  have hdom : IntegrableOn (fun w : ℝ => B * Real.exp (-γ * w)) (Ioi a) :=
    (integrableOn_exp_neg_mul_Ioi hγ a).const_mul B
  refine hdom.mono' ((hmeas.mul (by fun_prop)).aestronglyMeasurable) ?_
  filter_upwards with w
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  unfold threeEpochStep
  split_ifs
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

private theorem threeEpochStep_tail_integral {t₁ t₂ c₀ c₁ c₂ β : ℝ}
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (hβ : 0 < β) (u : ℝ) (hu : 0 ≤ u) :
    (∫ w in Ioi u, threeEpochStep t₁ t₂ c₀ c₁ c₂ w * Real.exp (-β * w)) =
      if u < t₁ then
        (c₀ * Real.exp (-β * u) + (c₁ - c₀) * Real.exp (-β * t₁) +
          (c₂ - c₁) * Real.exp (-β * t₂)) / β
      else if u < t₂ then
        (c₁ * Real.exp (-β * u) + (c₂ - c₁) * Real.exp (-β * t₂)) / β
      else
        c₂ * Real.exp (-β * u) / β := by
  have hInt := integrableOn_threeEpochStep_exp (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) ht₁ ht₁₂ hβ u hu
  split_ifs with hu1 hu2
  · have hu_split1 : Ioi u = Ioc u t₁ ∪ Ioi t₁ := (Set.Ioc_union_Ioi_eq_Ioi hu1.le).symm
    have hu_split2 : Ioi t₁ = Ioc t₁ t₂ ∪ Ioi t₂ := (Set.Ioc_union_Ioi_eq_Ioi ht₁₂.le).symm
    rw [hu_split1, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hInt.mono_set Set.Ioc_subset_Ioi_self) (hInt.mono_set (Set.Ioi_subset_Ioi hu1.le)),
      hu_split2, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hInt.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hu1.le)))
        (hInt.mono_set (Set.Ioi_subset_Ioi (hu1.le.trans ht₁₂.le)))]
    have h1 : (∫ w in Ioc u t₁, threeEpochStep t₁ t₂ c₀ c₁ c₂ w * Real.exp (-β * w)) =
        c₀ * (Real.exp (-β * t₁) - Real.exp (-β * u)) / (-β) := by
      have hcongr :
          (∫ w in Ioc u t₁, threeEpochStep t₁ t₂ c₀ c₁ c₂ w * Real.exp (-β * w)) =
            ∫ w in Ioc u t₁, c₀ * Real.exp (-β * w) := by
        apply setIntegral_congr_ae measurableSet_Ioc
        have hne : ∀ᵐ w ∂volume, w ≠ t₁ := by rw [ae_iff]; simp
        filter_upwards [hne] with w hne hw
        have hlt : w < t₁ := lt_of_le_of_ne hw.2 hne
        simp [threeEpochStep, hlt]
      rw [hcongr, integral_const_mul, integral_exp_mul_Ioc (neg_ne_zero.mpr hβ.ne') hu1.le]
      ring
    have h2 : (∫ w in Ioc t₁ t₂, threeEpochStep t₁ t₂ c₀ c₁ c₂ w * Real.exp (-β * w)) =
        c₁ * (Real.exp (-β * t₂) - Real.exp (-β * t₁)) / (-β) := by
      have hcongr :
          (∫ w in Ioc t₁ t₂, threeEpochStep t₁ t₂ c₀ c₁ c₂ w * Real.exp (-β * w)) =
            ∫ w in Ioc t₁ t₂, c₁ * Real.exp (-β * w) := by
        apply setIntegral_congr_ae measurableSet_Ioc
        have hne : ∀ᵐ w ∂volume, w ≠ t₂ := by rw [ae_iff]; simp
        filter_upwards [hne] with w hne hw
        have hge : ¬ w < t₁ := not_lt.mpr hw.1.le
        have hlt : w < t₂ := lt_of_le_of_ne hw.2 hne
        simp [threeEpochStep, hge, hlt]
      rw [hcongr, integral_const_mul, integral_exp_mul_Ioc (neg_ne_zero.mpr hβ.ne') ht₁₂.le]
      ring
    have h3 : (∫ w in Ioi t₂, threeEpochStep t₁ t₂ c₀ c₁ c₂ w * Real.exp (-β * w)) =
        c₂ * Real.exp (-β * t₂) / β := by
      have hcongr :
          (∫ w in Ioi t₂, threeEpochStep t₁ t₂ c₀ c₁ c₂ w * Real.exp (-β * w)) =
            ∫ w in Ioi t₂, c₂ * Real.exp (-β * w) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
        have hge1 : ¬ w < t₁ := not_lt.mpr (ht₁₂.le.trans hw.le)
        have hge2 : ¬ w < t₂ := not_lt.mpr hw.le
        simp [threeEpochStep, hge1, hge2]
      rw [hcongr, integral_const_mul, integral_exp_neg_mul_Ioi hβ t₂]
      ring
    rw [h1, h2, h3]
    field_simp [hβ.ne']
    ring
  · have hu_split : Ioi u = Ioc u t₂ ∪ Ioi t₂ := (Set.Ioc_union_Ioi_eq_Ioi hu2.le).symm
    rw [hu_split, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hInt.mono_set Set.Ioc_subset_Ioi_self) (hInt.mono_set (Set.Ioi_subset_Ioi hu2.le))]
    have h2 : (∫ w in Ioc u t₂, threeEpochStep t₁ t₂ c₀ c₁ c₂ w * Real.exp (-β * w)) =
        c₁ * (Real.exp (-β * t₂) - Real.exp (-β * u)) / (-β) := by
      have hcongr :
          (∫ w in Ioc u t₂, threeEpochStep t₁ t₂ c₀ c₁ c₂ w * Real.exp (-β * w)) =
            ∫ w in Ioc u t₂, c₁ * Real.exp (-β * w) := by
        apply setIntegral_congr_ae measurableSet_Ioc
        have hne : ∀ᵐ w ∂volume, w ≠ t₂ := by rw [ae_iff]; simp
        filter_upwards [hne] with w hne hw
        have hge : ¬ w < t₁ := not_lt.mpr ((le_of_not_gt hu1).trans hw.1.le)
        have hlt : w < t₂ := lt_of_le_of_ne hw.2 hne
        simp [threeEpochStep, hge, hlt]
      rw [hcongr, integral_const_mul, integral_exp_mul_Ioc (neg_ne_zero.mpr hβ.ne') hu2.le]
      ring
    have h3 : (∫ w in Ioi t₂, threeEpochStep t₁ t₂ c₀ c₁ c₂ w * Real.exp (-β * w)) =
        c₂ * Real.exp (-β * t₂) / β := by
      have hcongr :
          (∫ w in Ioi t₂, threeEpochStep t₁ t₂ c₀ c₁ c₂ w * Real.exp (-β * w)) =
            ∫ w in Ioi t₂, c₂ * Real.exp (-β * w) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
        have hge1 : ¬ w < t₁ := not_lt.mpr (ht₁₂.le.trans hw.le)
        have hge2 : ¬ w < t₂ := not_lt.mpr hw.le
        simp [threeEpochStep, hge1, hge2]
      rw [hcongr, integral_const_mul, integral_exp_neg_mul_Ioi hβ t₂]
      ring
    rw [h2, h3]
    field_simp [hβ.ne']
    ring
  · have hcongr :
        (∫ w in Ioi u, threeEpochStep t₁ t₂ c₀ c₁ c₂ w * Real.exp (-β * w)) =
          ∫ w in Ioi u, c₂ * Real.exp (-β * w) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
      have hge1 : ¬ w < t₁ := not_lt.mpr ((le_of_not_gt hu1).trans hw.le)
      have hge2 : ¬ w < t₂ := not_lt.mpr ((le_of_not_gt hu2).trans hw.le)
      simp [threeEpochStep, hge1, hge2]
    rw [hcongr, integral_const_mul, integral_exp_neg_mul_Ioi hβ u]
    ring

private theorem clockLaplaceFn_threeEpochStep {t₁ t₂ c₀ c₁ c₂ lam : ℝ}
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (hlam : 0 < lam) :
    clockLaplaceFn (threeEpochStep t₁ t₂ c₀ c₁ c₂) lam =
      (c₀ * (1 - Real.exp (-lam * t₁)) +
        c₁ * (Real.exp (-lam * t₁) - Real.exp (-lam * t₂)) +
        c₂ * Real.exp (-lam * t₂)) / lam := by
  unfold clockLaplaceFn
  have hcomm :
      (∫ u in Ioi (0 : ℝ), Real.exp (-lam * u) * threeEpochStep t₁ t₂ c₀ c₁ c₂ u) =
        ∫ u in Ioi (0 : ℝ), threeEpochStep t₁ t₂ c₀ c₁ c₂ u * Real.exp (-lam * u) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => mul_comm _ _
  rw [hcomm, threeEpochStep_tail_integral ht₁ ht₁₂ hlam 0 le_rfl, ite_eq_left ht₁]
  simp only [mul_zero, Real.exp_zero, mul_one]
  ring

private theorem doubletonNestedIntegral_threeEpochStep {t₁ t₂ c₀ c₁ c₂ α β : ℝ}
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (hβ : 0 < β) (hα : α ≠ 0) (hαβ : α < β) :
    doubletonNestedIntegral (threeEpochStep t₁ t₂ c₀ c₁ c₂) α β =
      let γ := β - α
      (c₀ / β) * (c₀ * (1 - Real.exp (-γ * t₁)) / γ +
        ((c₁ - c₀) * Real.exp (-β * t₁) + (c₂ - c₁) * Real.exp (-β * t₂)) *
          (Real.exp (α * t₁) - 1) / α) +
      (c₁ / β) * (c₁ * (Real.exp (-γ * t₁) - Real.exp (-γ * t₂)) / γ +
        ((c₂ - c₁) * Real.exp (-β * t₂)) *
          (Real.exp (α * t₂) - Real.exp (α * t₁)) / α) +
      (c₂ / β) * (c₂ * Real.exp (-γ * t₂) / γ) := by
  set γ : ℝ := β - α
  have hγ : 0 < γ := sub_pos.mpr hαβ
  let f := threeEpochStep t₁ t₂ c₀ c₁ c₂
  let G : ℝ → ℝ := fun u =>
    if u < t₁ then
      (c₀ * Real.exp (-β * u) + (c₁ - c₀) * Real.exp (-β * t₁) +
        (c₂ - c₁) * Real.exp (-β * t₂)) / β
    else if u < t₂ then
      (c₁ * Real.exp (-β * u) + (c₂ - c₁) * Real.exp (-β * t₂)) / β
    else
      c₂ * Real.exp (-β * u) / β
  have hcongr :
      doubletonNestedIntegral f α β = ∫ u in Ioi (0 : ℝ), f u * Real.exp (α * u) * G u := by
    unfold doubletonNestedIntegral
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [threeEpochStep_tail_integral ht₁ ht₁₂ hβ u hu.le]
  rw [hcongr]
  have hpiece0 :
      IntegrableOn (fun u => f u * Real.exp (α * u) * G u) (Ioc 0 t₁) := by
    have hcont : Continuous (fun u : ℝ =>
        c₀ * Real.exp (α * u) *
          ((c₀ * Real.exp (-β * u) + (c₁ - c₀) * Real.exp (-β * t₁) +
            (c₂ - c₁) * Real.exp (-β * t₂)) / β)) := by fun_prop
    refine (hcont.intervalIntegrable 0 t₁).1.congr ?_
    have hne : ∀ᵐ u ∂volume, u ≠ t₁ := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioc] with u hne hu
    have hlt : u < t₁ := lt_of_le_of_ne hu.2 hne
    simp [f, G, threeEpochStep, hlt]
  have hpiece1 :
      IntegrableOn (fun u => f u * Real.exp (α * u) * G u) (Ioc t₁ t₂) := by
    have hcont : Continuous (fun u : ℝ =>
        c₁ * Real.exp (α * u) *
          ((c₁ * Real.exp (-β * u) + (c₂ - c₁) * Real.exp (-β * t₂)) / β)) := by fun_prop
    refine (hcont.intervalIntegrable t₁ t₂).1.congr ?_
    have hne : ∀ᵐ u ∂volume, u ≠ t₂ := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioc] with u hne hu
    have hge : ¬ u < t₁ := not_lt.mpr hu.1.le
    have hlt : u < t₂ := lt_of_le_of_ne hu.2 hne
    simp [f, G, threeEpochStep, hge, hlt]
  have hpiece2 :
      IntegrableOn (fun u => f u * Real.exp (α * u) * G u) (Ioi t₂) := by
    have hbase : IntegrableOn (fun u : ℝ => (c₂ * c₂ / β) * Real.exp (-γ * u)) (Ioi t₂) :=
      (integrableOn_exp_neg_mul_Ioi hγ t₂).const_mul _
    refine hbase.congr_fun (fun u hu => ?_) measurableSet_Ioi
    have hge1 : ¬ u < t₁ := not_lt.mpr (ht₁₂.le.trans hu.le)
    have hge2 : ¬ u < t₂ := not_lt.mpr hu.le
    simp only [f, G, threeEpochStep, hge1, hge2, ↓reduceIte]
    have hexp : Real.exp (α * u) * Real.exp (-β * u) = Real.exp (-γ * u) := by
      rw [← Real.exp_add]; congr 1; dsimp [γ]; ring
    calc
      c₂ * c₂ / β * Real.exp (-γ * u) = c₂ * c₂ / β * (Real.exp (α * u) * Real.exp (-β * u)) := by
        rw [hexp]
      _ = c₂ * Real.exp (α * u) * (c₂ * Real.exp (-β * u) / β) := by ring
  have hsplit1 : Ioi (0 : ℝ) = Ioc 0 t₁ ∪ Ioi t₁ := (Set.Ioc_union_Ioi_eq_Ioi ht₁.le).symm
  have hsplit2 : Ioi t₁ = Ioc t₁ t₂ ∪ Ioi t₂ := (Set.Ioc_union_Ioi_eq_Ioi ht₁₂.le).symm
  rw [hsplit1, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hpiece0
    (by rw [hsplit2]; exact hpiece1.union hpiece2),
    hsplit2, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hpiece1 hpiece2]
  have hval0 :
      (∫ u in Ioc 0 t₁, f u * Real.exp (α * u) * G u) =
        (c₀ / β) * (c₀ * (1 - Real.exp (-γ * t₁)) / γ +
          ((c₁ - c₀) * Real.exp (-β * t₁) + (c₂ - c₁) * Real.exp (-β * t₂)) *
            (Real.exp (α * t₁) - 1) / α) := by
    let K₀ : ℝ := (c₁ - c₀) * Real.exp (-β * t₁) + (c₂ - c₁) * Real.exp (-β * t₂)
    have hc0 :
        (∫ u in Ioc 0 t₁, f u * Real.exp (α * u) * G u) =
          ∫ u in Ioc 0 t₁, ((c₀ * c₀ / β) * Real.exp (-γ * u) +
            (c₀ * K₀ / β) * Real.exp (α * u)) := by
      apply setIntegral_congr_ae measurableSet_Ioc
      have hne : ∀ᵐ u ∂volume, u ≠ t₁ := by rw [ae_iff]; simp
      filter_upwards [hne] with u hne hu
      have hlt : u < t₁ := lt_of_le_of_ne hu.2 hne
      simp only [f, G, threeEpochStep, hlt, ↓reduceIte]
      have hexp : Real.exp (α * u) * Real.exp (-β * u) = Real.exp (-γ * u) := by
        rw [← Real.exp_add]; congr 1; dsimp [γ]; ring
      dsimp [K₀]
      calc
        c₀ * Real.exp (α * u) *
            ((c₀ * Real.exp (-β * u) + (c₁ - c₀) * Real.exp (-β * t₁) +
              (c₂ - c₁) * Real.exp (-β * t₂)) / β)
            = (c₀ * c₀ / β) * (Real.exp (α * u) * Real.exp (-β * u)) +
                (c₀ * ((c₁ - c₀) * Real.exp (-β * t₁) + (c₂ - c₁) * Real.exp (-β * t₂)) / β) *
                  Real.exp (α * u) := by ring
        _ = _ := by rw [hexp]
    rw [hc0, integral_add
      ((Continuous.intervalIntegrable (by fun_prop) 0 t₁).1)
      ((Continuous.intervalIntegrable (by fun_prop) 0 t₁).1),
      integral_const_mul, integral_const_mul,
      integral_exp_mul_Ioc (neg_ne_zero.mpr hγ.ne') ht₁.le,
      integral_exp_mul_Ioc hα ht₁.le]
    simp only [mul_zero, Real.exp_zero, K₀]
    field_simp [hβ.ne', hγ.ne', hα]
    ring
  have hval1 :
      (∫ u in Ioc t₁ t₂, f u * Real.exp (α * u) * G u) =
        (c₁ / β) * (c₁ * (Real.exp (-γ * t₁) - Real.exp (-γ * t₂)) / γ +
          ((c₂ - c₁) * Real.exp (-β * t₂)) *
            (Real.exp (α * t₂) - Real.exp (α * t₁)) / α) := by
    let K₁ : ℝ := (c₂ - c₁) * Real.exp (-β * t₂)
    have hc1 :
        (∫ u in Ioc t₁ t₂, f u * Real.exp (α * u) * G u) =
          ∫ u in Ioc t₁ t₂, ((c₁ * c₁ / β) * Real.exp (-γ * u) +
            (c₁ * K₁ / β) * Real.exp (α * u)) := by
      apply setIntegral_congr_ae measurableSet_Ioc
      have hne : ∀ᵐ u ∂volume, u ≠ t₂ := by rw [ae_iff]; simp
      filter_upwards [hne] with u hne hu
      have hge : ¬ u < t₁ := not_lt.mpr hu.1.le
      have hlt : u < t₂ := lt_of_le_of_ne hu.2 hne
      simp only [f, G, threeEpochStep, hge, hlt, ↓reduceIte]
      have hexp : Real.exp (α * u) * Real.exp (-β * u) = Real.exp (-γ * u) := by
        rw [← Real.exp_add]; congr 1; dsimp [γ]; ring
      dsimp [K₁]
      calc
        c₁ * Real.exp (α * u) *
            ((c₁ * Real.exp (-β * u) + (c₂ - c₁) * Real.exp (-β * t₂)) / β)
            = (c₁ * c₁ / β) * (Real.exp (α * u) * Real.exp (-β * u)) +
                (c₁ * ((c₂ - c₁) * Real.exp (-β * t₂)) / β) * Real.exp (α * u) := by ring
        _ = _ := by rw [hexp]
    rw [hc1, integral_add
      ((Continuous.intervalIntegrable (by fun_prop) t₁ t₂).1)
      ((Continuous.intervalIntegrable (by fun_prop) t₁ t₂).1),
      integral_const_mul, integral_const_mul,
      integral_exp_mul_Ioc (neg_ne_zero.mpr hγ.ne') ht₁₂.le,
      integral_exp_mul_Ioc hα ht₁₂.le]
    dsimp only [K₁]
    field_simp [hβ.ne', hγ.ne', hα]
    ring
  have hval2 :
      (∫ u in Ioi t₂, f u * Real.exp (α * u) * G u) =
        (c₂ / β) * (c₂ * Real.exp (-γ * t₂) / γ) := by
    have hc2 :
        (∫ u in Ioi t₂, f u * Real.exp (α * u) * G u) =
          ∫ u in Ioi t₂, (c₂ * c₂ / β) * Real.exp (-γ * u) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hge1 : ¬ u < t₁ := not_lt.mpr (ht₁₂.le.trans hu.le)
      have hge2 : ¬ u < t₂ := not_lt.mpr hu.le
      simp only [f, G, threeEpochStep, hge1, hge2, ↓reduceIte]
      have hexp : Real.exp (α * u) * Real.exp (-β * u) = Real.exp (-γ * u) := by
        rw [← Real.exp_add]; congr 1; dsimp [γ]; ring
      calc
        c₂ * Real.exp (α * u) * (c₂ * Real.exp (-β * u) / β)
            = (c₂ * c₂ / β) * (Real.exp (α * u) * Real.exp (-β * u)) := by ring
        _ = _ := by rw [hexp]
    rw [hc2, integral_const_mul, integral_exp_neg_mul_Ioi hγ t₂]
    ring
  rw [hval0, hval1, hval2]
  dsimp only [γ]
  ring

private theorem exp_neg_mul_neg_log {p : ℝ} (hp : 0 < p) (n : ℕ) :
    Real.exp (-((n : ℝ) * (-Real.log p))) = p ^ n := by
  rw [show -((n : ℝ) * (-Real.log p)) = (n : ℝ) * Real.log p by ring,
    Real.exp_nat_mul, Real.exp_log hp]

private theorem exp_pos_mul_neg_log {p : ℝ} (hp : 0 < p) (n : ℕ) :
    Real.exp ((n : ℝ) * (-Real.log p)) = (p ^ n)⁻¹ := by
  rw [show (n : ℝ) * (-Real.log p) = -((n : ℝ) * Real.log p) by ring,
    Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp]

theorem doubletonFirstOrderForm_reversal_neg :
    doubletonFirstOrderForm doubletonReversalHistory < 0 := by
  let t₁ : ℝ := -Real.log (99 / 100)
  let t₂ : ℝ := -Real.log (1 / 3)
  have ht₁ : 0 < t₁ := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  have ht₁₂ : t₁ < t₂ := neg_lt_neg (Real.log_lt_log (by norm_num) (by norm_num))
  have hrev : doubletonReversalHistory = threeEpochStep t₁ t₂ 10000 1 20 := rfl
  rw [hrev]
  unfold doubletonFirstOrderForm
  rw [clockLaplaceFn_threeEpochStep ht₁ ht₁₂ (by norm_num),
    clockLaplaceFn_threeEpochStep ht₁ ht₁₂ (by norm_num),
    doubletonNestedIntegral_threeEpochStep ht₁ ht₁₂ (by norm_num) (by norm_num) (by norm_num),
    doubletonNestedIntegral_threeEpochStep ht₁ ht₁₂ (by norm_num) (by norm_num) (by norm_num),
    doubletonNestedIntegral_threeEpochStep ht₁ ht₁₂ (by norm_num) (by norm_num) (by norm_num)]
  have e1_m1 : Real.exp (-1 * t₁) = (99 / 100 : ℝ) := by
    simpa [t₁] using exp_neg_mul_neg_log (p := 99 / 100) (by norm_num) 1
  have e1_m2 : Real.exp (-2 * t₁) = (99 / 100 : ℝ) ^ 2 := by
    simpa [t₁, neg_mul] using exp_neg_mul_neg_log (p := 99 / 100) (by norm_num) 2
  have e1_m3 : Real.exp (-3 * t₁) = (99 / 100 : ℝ) ^ 3 := by
    simpa [t₁, neg_mul] using exp_neg_mul_neg_log (p := 99 / 100) (by norm_num) 3
  have e1_m6 : Real.exp (-6 * t₁) = (99 / 100 : ℝ) ^ 6 := by
    simpa [t₁, neg_mul] using exp_neg_mul_neg_log (p := 99 / 100) (by norm_num) 6
  have e1_p2 : Real.exp (2 * t₁) = ((99 / 100 : ℝ) ^ 2)⁻¹ := by
    simpa [t₁] using exp_pos_mul_neg_log (p := 99 / 100) (by norm_num) 2
  have e1_p3 : Real.exp (3 * t₁) = ((99 / 100 : ℝ) ^ 3)⁻¹ := by
    simpa [t₁] using exp_pos_mul_neg_log (p := 99 / 100) (by norm_num) 3
  have e2_m1 : Real.exp (-1 * t₂) = (1 / 3 : ℝ) := by
    simpa [t₂] using exp_neg_mul_neg_log (p := 1 / 3) (by norm_num) 1
  have e2_m2 : Real.exp (-2 * t₂) = (1 / 3 : ℝ) ^ 2 := by
    simpa [t₂, neg_mul] using exp_neg_mul_neg_log (p := 1 / 3) (by norm_num) 2
  have e2_m3 : Real.exp (-3 * t₂) = (1 / 3 : ℝ) ^ 3 := by
    simpa [t₂, neg_mul] using exp_neg_mul_neg_log (p := 1 / 3) (by norm_num) 3
  have e2_m6 : Real.exp (-6 * t₂) = (1 / 3 : ℝ) ^ 6 := by
    simpa [t₂, neg_mul] using exp_neg_mul_neg_log (p := 1 / 3) (by norm_num) 6
  have e2_p2 : Real.exp (2 * t₂) = ((1 / 3 : ℝ) ^ 2)⁻¹ := by
    simpa [t₂] using exp_pos_mul_neg_log (p := 1 / 3) (by norm_num) 2
  have e2_p3 : Real.exp (3 * t₂) = ((1 / 3 : ℝ) ^ 3)⁻¹ := by
    simpa [t₂] using exp_pos_mul_neg_log (p := 1 / 3) (by norm_num) 3
  have hsub1 : -(3 - 2 : ℝ) = -1 := by norm_num
  have hsub2 : -(1 - (-2 : ℝ)) = -3 := by norm_num
  have hsub3 : -(6 - 3 : ℝ) = -3 := by norm_num
  dsimp only
  rw [hsub1, hsub2, hsub3, e1_m1, e1_m2, e1_m3, e1_m6, e1_p2, e1_p3,
    e2_m1, e2_m2, e2_m3, e2_m6, e2_p2, e2_p3]
  norm_num

theorem three_sample_doubleton_reversal_witness :
    doubletonFirstOrderForm (fun _ => 1) = 1 / 9 ∧
    (∀ u : ℝ, 0 < doubletonReversalHistory u) ∧
    doubletonFirstOrderForm doubletonReversalHistory < 0 := by
  refine ⟨doubletonFirstOrderForm_const_one, fun u => ?_, doubletonFirstOrderForm_reversal_neg⟩
  unfold doubletonReversalHistory
  split_ifs <;> norm_num

def kimuraRate : Fin 3 → ℝ
  | 0 => 1
  | 1 => 3
  | 2 => 6

private theorem one_le_kimuraRate (i : Fin 3) : 1 ≤ kimuraRate i := by
  fin_cases i <;> norm_num [kimuraRate]

noncomputable def kimuraNeutralSemigroup (t : ℝ) (i j : Fin 3) : ℝ :=
  if i = j then Real.exp (-kimuraRate i * t) else 0

noncomputable def kimuraSelectionMat (i j : Fin 3) : ℝ :=
  match i, j with
  | 0, 1 => 1 / 10
  | 1, 0 => -2
  | 1, 2 => 6 / 35
  | 2, 1 => -3
  | _, _ => 0

private theorem kimuraSelectionMat_row_sum_le (i : Fin 3) :
    ∑ m : Fin 3, |kimuraSelectionMat i m| ≤ 3 := by
  fin_cases i <;> norm_num [kimuraSelectionMat, Fin.sum_univ_three]

noncomputable def kimuraDysonTerm (f : ℝ → ℝ) : ℕ → ℝ → Fin 3 → Fin 3 → ℝ
  | 0, w, i, j => kimuraNeutralSemigroup w i j
  | k + 1, w, i, j =>
      Real.exp (-kimuraRate i * w) *
        ∫ u in Ioc (0 : ℝ) w,
          Real.exp (kimuraRate i * u) * f u *
            ∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j

noncomputable def kimuraFlow (f : ℝ → ℝ) (s w : ℝ) (i j : Fin 3) : ℝ :=
  ∑' k : ℕ, s ^ k * kimuraDysonTerm f k w i j

noncomputable def selectedMomentMatrix (f : ℝ → ℝ) (s : ℝ) (i j : Fin 3) : ℝ :=
  ∫ w in Ioi (0 : ℝ), f w * kimuraFlow f s w i j

noncomputable def kimuraModeDerivZero : Fin 3 → ℝ
  | 0 => 1
  | 1 => -(1 / 2)
  | 2 => 1 / 5

noncomputable def selectedModeExpect (f : ℝ → ℝ) (s : ℝ) (c : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, kimuraModeDerivZero i * selectedMomentMatrix f s i j * c j

noncomputable def selectedSingletonSfs (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  selectedModeExpect f s ![3 / 2, -3, 0]

noncomputable def selectedDoubletonSfs (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  selectedModeExpect f s ![3 / 2, 3, 0]

noncomputable def selectedDoubletonProportion (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  selectedDoubletonSfs f s / (selectedSingletonSfs f s + selectedDoubletonSfs f s)

noncomputable def selectedDoubletonFunctional (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 * (clockLaplaceFn f 1) ^ 2 * selectedDoubletonProportion f s

private theorem continuousOn_kimuraDysonTerm_and_bound {f : ℝ → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ u ∈ Ioi (0 : ℝ), |f u| ≤ M) :
    ∀ k : ℕ, (∀ i j : Fin 3, ContinuousOn (fun w => kimuraDysonTerm f k w i j) (Ici 0)) ∧
      ∀ w : ℝ, 0 ≤ w → ∀ i j : Fin 3,
        |kimuraDysonTerm f k w i j| ≤
          Real.exp (-w) * ((3 * M * w) ^ k / (k.factorial : ℝ))
  | 0 => by
    refine ⟨fun i j => ?_, fun w hw i j => ?_⟩
    · unfold kimuraDysonTerm kimuraNeutralSemigroup
      split_ifs <;> exact (by fun_prop : Continuous _).continuousOn
    · unfold kimuraDysonTerm kimuraNeutralSemigroup
      split_ifs
      · rw [abs_of_pos (Real.exp_pos _), pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
          mul_one]
        exact Real.exp_le_exp.mpr (by nlinarith [one_le_kimuraRate i])
      · rw [abs_zero]
        positivity
  | k + 1 => by
    obtain ⟨ih_cont, ih_bdd⟩ := continuousOn_kimuraDysonTerm_and_bound hf_meas hM hf_bdd k
    have hstep_int (i j : Fin 3) (R : ℝ) (hR : 0 ≤ R) :
        IntervalIntegrable (fun u : ℝ =>
          Real.exp (kimuraRate i * u) * f u *
            ∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j) volume 0 R := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
      let g : ℝ → ℝ := fun u =>
        Real.exp (kimuraRate i * u) * f u *
          ∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j
      have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioc 0 R)) := by
        have h1 : AEStronglyMeasurable (fun u => Real.exp (kimuraRate i * u) * f u)
            (volume.restrict (Ioc 0 R)) :=
          ((by fun_prop : Continuous (fun u : ℝ => Real.exp (kimuraRate i * u))).measurable.mul
            hf_meas).aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun u =>
            ∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j)
            (volume.restrict (Ioc 0 R)) := by
          refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun m _ => ?_
          have hcm : ContinuousOn (fun u => kimuraDysonTerm f k u m j) (Ioc 0 R) :=
            (ih_cont m j).mono (fun u hu => hu.1.le)
          exact (hcm.aestronglyMeasurable measurableSet_Ioc).const_mul _
        exact h1.mul h2
      have hdom : IntegrableOn (fun u : ℝ =>
          Real.exp ((kimuraRate i - 1) * u) * (3 * M) ^ (k + 1) *
            (u ^ k / (k.factorial : ℝ))) (Ioc 0 R) :=
        (Continuous.intervalIntegrable (by fun_prop) 0 R).1
      refine hdom.mono' hg_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 ≤ u := hu.1.le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hsum_le : |∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j| ≤
          3 * (Real.exp (-u) * ((3 * M * u) ^ k / (k.factorial : ℝ))) := by
        calc
          |∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j|
              ≤ ∑ m : Fin 3, |kimuraSelectionMat i m * kimuraDysonTerm f k u m j| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ m : Fin 3, |kimuraSelectionMat i m| *
                (Real.exp (-u) * ((3 * M * u) ^ k / (k.factorial : ℝ))) := by
                refine Finset.sum_le_sum fun m _ => ?_
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (ih_bdd u hu0 m j) (abs_nonneg _)
          _ = (∑ m : Fin 3, |kimuraSelectionMat i m|) *
                (Real.exp (-u) * ((3 * M * u) ^ k / (k.factorial : ℝ))) := by
                rw [← Finset.sum_mul]
          _ ≤ 3 * (Real.exp (-u) * ((3 * M * u) ^ k / (k.factorial : ℝ))) :=
                mul_le_mul_of_nonneg_right (kimuraSelectionMat_row_sum_le i) (by positivity)
      calc
        Real.exp (kimuraRate i * u) * |f u| *
            |∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j|
            ≤ Real.exp (kimuraRate i * u) * M *
                (3 * (Real.exp (-u) * ((3 * M * u) ^ k / (k.factorial : ℝ)))) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (hf_bdd u hu.1) (Real.exp_pos _).le)
                hsum_le (abs_nonneg _) (by positivity)
        _ = Real.exp ((kimuraRate i - 1) * u) * (3 * M) ^ (k + 1) *
              (u ^ k / (k.factorial : ℝ)) := by
              have hexp : Real.exp (kimuraRate i * u) * Real.exp (-u) =
                  Real.exp ((kimuraRate i - 1) * u) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [mul_pow, pow_succ]
              calc
                Real.exp (kimuraRate i * u) * M *
                    (3 * (Real.exp (-u) * ((3 * M) ^ k * u ^ k / (k.factorial : ℝ))))
                    = (Real.exp (kimuraRate i * u) * Real.exp (-u)) *
                        ((3 * M) ^ k * (3 * M)) * (u ^ k / (k.factorial : ℝ)) := by ring
                _ = Real.exp ((kimuraRate i - 1) * u) *
                      ((3 * M) ^ k * (3 * M)) * (u ^ k / (k.factorial : ℝ)) := by rw [hexp]
    refine ⟨fun i j => ?_, fun w hw i j => ?_⟩
    · have hprim : ContinuousOn (fun w : ℝ =>
          ∫ u in Ioc (0 : ℝ) w,
            Real.exp (kimuraRate i * u) * f u *
              ∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j) (Ici 0) := by
        intro w hw
        have hIcc : ContinuousOn (fun x : ℝ =>
            ∫ u in (0 : ℝ)..x,
              Real.exp (kimuraRate i * u) * f u *
                ∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j)
            (Icc (0 : ℝ) (w + 1)) := by
          have h0w1 : (0 : ℝ) ≤ w + 1 := by linarith [Set.mem_Ici.mp hw]
          have hInt : IntegrableOn (fun u : ℝ =>
              Real.exp (kimuraRate i * u) * f u *
                ∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j)
              [[(0 : ℝ), w + 1]] := by
            rw [Set.uIcc_of_le h0w1, integrableOn_Icc_iff_integrableOn_Ioc]
            exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h0w1).mp
              (hstep_int i j (w + 1) h0w1)
          have hc := intervalIntegral.continuousOn_primitive_interval hInt
          rwa [Set.uIcc_of_le h0w1] at hc
        have hmem : w ∈ Icc (0 : ℝ) (w + 1) := ⟨hw, by linarith⟩
        have hnhds : Icc (0 : ℝ) (w + 1) ∈ 𝓝[Ici (0 : ℝ)] w := by
          rw [mem_nhdsWithin]
          refine ⟨Iio (w + 1), isOpen_Iio, by change w < w + 1; linarith, ?_⟩
          intro x hx
          exact ⟨hx.2, hx.1.le⟩
        have hcw := (hIcc w hmem).mono_of_mem_nhdsWithin hnhds
        refine hcw.congr (fun x hx => ?_) ?_
        · exact (intervalIntegral.integral_of_le hx).symm
        · exact (intervalIntegral.integral_of_le hw).symm
      exact (Continuous.continuousOn (by fun_prop)).mul hprim
    · unfold kimuraDysonTerm
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hnorm := MeasureTheory.norm_integral_le_integral_norm
        (μ := volume.restrict (Ioc (0 : ℝ) w))
        (f := fun u : ℝ =>
          Real.exp (kimuraRate i * u) * f u *
            ∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j)
      have hbound_int :
          (∫ u in Ioc (0 : ℝ) w,
            |Real.exp (kimuraRate i * u) * f u *
              ∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j|) ≤
            ∫ u in Ioc (0 : ℝ) w,
              Real.exp (kimuraRate i * w - w) * (3 * M) ^ (k + 1) *
                (u ^ k / (k.factorial : ℝ)) := by
        apply MeasureTheory.setIntegral_mono_on
        · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hw).mp (hstep_int i j w hw)).norm
        · exact (Continuous.intervalIntegrable (by fun_prop) 0 w).1
        · exact measurableSet_Ioc
        · intro u hu
          have hu0 : 0 ≤ u := hu.1.le
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hsum_le : |∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j| ≤
              3 * (Real.exp (-u) * ((3 * M * u) ^ k / (k.factorial : ℝ))) := by
            calc
              |∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j|
                  ≤ ∑ m : Fin 3, |kimuraSelectionMat i m * kimuraDysonTerm f k u m j| :=
                    Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ m : Fin 3, |kimuraSelectionMat i m| *
                    (Real.exp (-u) * ((3 * M * u) ^ k / (k.factorial : ℝ))) := by
                    refine Finset.sum_le_sum fun m _ => ?_
                    rw [abs_mul]
                    exact mul_le_mul_of_nonneg_left (ih_bdd u hu0 m j) (abs_nonneg _)
              _ = (∑ m : Fin 3, |kimuraSelectionMat i m|) *
                    (Real.exp (-u) * ((3 * M * u) ^ k / (k.factorial : ℝ))) := by
                    rw [← Finset.sum_mul]
              _ ≤ 3 * (Real.exp (-u) * ((3 * M * u) ^ k / (k.factorial : ℝ))) :=
                    mul_le_mul_of_nonneg_right (kimuraSelectionMat_row_sum_le i) (by positivity)
          have hexp_le : Real.exp ((kimuraRate i - 1) * u) ≤ Real.exp (kimuraRate i * w - w) := by
            apply Real.exp_le_exp.mpr
            have hr : 0 ≤ kimuraRate i - 1 := sub_nonneg.mpr (one_le_kimuraRate i)
            nlinarith [hu.2]
          calc
            Real.exp (kimuraRate i * u) * |f u| *
                |∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j|
                ≤ Real.exp (kimuraRate i * u) * M *
                    (3 * (Real.exp (-u) * ((3 * M * u) ^ k / (k.factorial : ℝ)))) := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left (hf_bdd u hu.1) (Real.exp_pos _).le)
                    hsum_le (abs_nonneg _) (by positivity)
            _ = Real.exp ((kimuraRate i - 1) * u) * (3 * M) ^ (k + 1) *
                  (u ^ k / (k.factorial : ℝ)) := by
                  have hexp : Real.exp (kimuraRate i * u) * Real.exp (-u) =
                      Real.exp ((kimuraRate i - 1) * u) := by
                    rw [← Real.exp_add]; congr 1; ring
                  rw [mul_pow, pow_succ]
                  calc
                    Real.exp (kimuraRate i * u) * M *
                        (3 * (Real.exp (-u) * ((3 * M) ^ k * u ^ k / (k.factorial : ℝ))))
                        = (Real.exp (kimuraRate i * u) * Real.exp (-u)) *
                            ((3 * M) ^ k * (3 * M)) * (u ^ k / (k.factorial : ℝ)) := by ring
                    _ = _ := by rw [hexp]
            _ ≤ Real.exp (kimuraRate i * w - w) * (3 * M) ^ (k + 1) *
                  (u ^ k / (k.factorial : ℝ)) := by
                  have hnn : 0 ≤ (3 * M) ^ (k + 1) * (u ^ k / (k.factorial : ℝ)) := by positivity
                  rw [mul_assoc, mul_assoc]
                  exact mul_le_mul_of_nonneg_right hexp_le hnn
      have hrhs :
          (∫ u in Ioc (0 : ℝ) w,
            Real.exp (kimuraRate i * w - w) * (3 * M) ^ (k + 1) *
              (u ^ k / (k.factorial : ℝ))) =
            Real.exp (kimuraRate i * w - w) *
              ((3 * M * w) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
        rw [← intervalIntegral.integral_of_le hw,
          show (fun u : ℝ => Real.exp (kimuraRate i * w - w) * (3 * M) ^ (k + 1) *
              (u ^ k / (k.factorial : ℝ))) =
            fun u => (Real.exp (kimuraRate i * w - w) * (3 * M) ^ (k + 1) / (k.factorial : ℝ)) *
              u ^ k by funext u; ring,
          intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
          sub_zero, Nat.factorial_succ, Nat.cast_mul, mul_pow]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hk1, hkf]
        rw [mul_pow, mul_pow]
        ring
      have htot :
          |∫ u in Ioc (0 : ℝ) w,
            Real.exp (kimuraRate i * u) * f u *
              ∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j| ≤
            Real.exp (kimuraRate i * w - w) *
              ((3 * M * w) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
        calc
          _ ≤ ∫ u in Ioc (0 : ℝ) w,
                |Real.exp (kimuraRate i * u) * f u *
                  ∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j| := by
                simpa only [Real.norm_eq_abs] using hnorm
          _ ≤ _ := hbound_int
          _ = _ := hrhs
      calc
        Real.exp (-kimuraRate i * w) *
            |∫ u in Ioc (0 : ℝ) w,
              Real.exp (kimuraRate i * u) * f u *
                ∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j|
            ≤ Real.exp (-kimuraRate i * w) *
                (Real.exp (kimuraRate i * w - w) *
                  ((3 * M * w) ^ (k + 1) / ((k + 1).factorial : ℝ))) :=
              mul_le_mul_of_nonneg_left htot (Real.exp_pos _).le
        _ = Real.exp (-w) * ((3 * M * w) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
              rw [← mul_assoc, ← Real.exp_add]
              congr 2
              ring

private theorem integral_exp_neg_pow_div_factorial (k : ℕ) :
    IntegrableOn (fun w : ℝ => Real.exp (-w) * (w ^ k / (k.factorial : ℝ))) (Ioi 0) ∧
    (∫ w in Ioi (0 : ℝ), Real.exp (-w) * (w ^ k / (k.factorial : ℝ))) = 1 := by
  let P : ℕ → ℝ → ℝ := fun n w => ∑ r ∈ range (n + 1), w ^ r / (r.factorial : ℝ)
  have hP_deriv : ∀ n : ℕ, ∀ w : ℝ,
      HasDerivAt (P (n + 1)) (P n w) w := by
    intro n
    induction n with
    | zero =>
      intro w
      have hfun : P 1 = fun t : ℝ => 1 + t := by
        funext t
        simp [P, Finset.sum_range_succ]
      rw [hfun]
      have hd := (hasDerivAt_const w (1 : ℝ)).add (hasDerivAt_id' w)
      convert hd using 1
      simp [P]
    | succ m ih =>
      intro w
      have hfun : P (m + 2) = fun t : ℝ => P (m + 1) t + t ^ (m + 2) / ((m + 2).factorial : ℝ) := by
        funext t
        simp [P, Finset.sum_range_succ]
      rw [hfun]
      have hterm : HasDerivAt (fun t : ℝ => t ^ (m + 2) / ((m + 2).factorial : ℝ))
          (w ^ (m + 1) / ((m + 1).factorial : ℝ)) w := by
        have h1 := ((hasDerivAt_id' w).pow (m + 2)).div_const ((m + 2).factorial : ℝ)
        convert h1 using 1
        rw [Nat.factorial_succ (m + 1), Nat.cast_mul]
        have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have hmf : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
        have hsub : m + 2 - 1 = m + 1 := by omega
        rw [hsub, mul_one]
        field_simp [hm2, hmf]
      have hadd := (ih w).add hterm
      convert hadd using 1
      simp [P, Finset.sum_range_succ]
  let F : ℝ → ℝ := fun w => -Real.exp (-w) * P k w
  have hF_deriv (w : ℝ) :
      HasDerivAt F (Real.exp (-w) * (w ^ k / (k.factorial : ℝ))) w := by
    have hexp : HasDerivAt (fun t : ℝ => -Real.exp (-t)) (Real.exp (-w)) w := by
      have h := (((hasDerivAt_id' w).const_mul (-1 : ℝ)).exp).neg
      have hfun : (fun t : ℝ => -Real.exp (-t)) = fun t => -Real.exp (-1 * t) := by
        funext t; simp
      rw [hfun]
      convert h using 1
      simp
    cases k with
    | zero =>
      have hfun : F = fun t : ℝ => -Real.exp (-t) := by
        funext t
        simp [F, P]
      rw [hfun]
      simpa using hexp
    | succ m =>
      have hmul := hexp.mul (hP_deriv m w)
      convert hmul using 1
      have hdiff : P (m + 1) w - P m w = w ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        simp [P, Finset.sum_range_succ]
      calc
        Real.exp (-w) * (w ^ (m + 1) / ((m + 1).factorial : ℝ))
            = Real.exp (-w) * (P (m + 1) w - P m w) := by rw [hdiff]
        _ = Real.exp (-w) * P (m + 1) w + -Real.exp (-w) * P m w := by ring
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have hfun : F = fun w => ∑ r ∈ range (k + 1), -(w ^ r * Real.exp (-w) / (r.factorial : ℝ)) := by
      funext w
      dsimp [F, P]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [hfun]
    have hsum : Tendsto (fun w : ℝ =>
        ∑ r ∈ range (k + 1), -(w ^ r * Real.exp (-w) / (r.factorial : ℝ)))
        atTop (𝓝 (∑ _r ∈ range (k + 1), (0 : ℝ))) :=
      tendsto_finsetSum _ fun r _ => by
        simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero r).div_const
          (r.factorial : ℝ)).neg
    simpa using hsum
  have hnn : ∀ w ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (-w) * (w ^ k / (k.factorial : ℝ)) :=
    fun w hw => by have hw0 : 0 ≤ w := hw.le; positivity
  have hF0 : F 0 = -1 := by
    dsimp [F, P]
    rw [Finset.sum_range_succ']
    simp
  have hF_cont : ContinuousWithinAt F (Ici (0 : ℝ)) 0 :=
    (by dsimp [F, P]; fun_prop : Continuous F).continuousWithinAt
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hF_cont (fun w _ => hF_deriv w) hnn hF_lim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hF_cont (fun w _ => hF_deriv w) hnn hF_lim, hF0]
  ring

theorem kimuraFlow_volterra {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, ∀ u ∈ Ioi (0 : ℝ), |f u| ≤ M)
    (s : ℝ) {w : ℝ} (hw : 0 ≤ w) (i j : Fin 3) :
    kimuraFlow f s w i j =
      kimuraNeutralSemigroup w i j +
        s * (Real.exp (-kimuraRate i * w) *
          ∫ u in Ioc (0 : ℝ) w,
            Real.exp (kimuraRate i * u) * f u *
              ∑ m : Fin 3, kimuraSelectionMat i m * kimuraFlow f s u m j) := by
  obtain ⟨M₀, hM₀⟩ := hf_bdd
  let M : ℝ := max M₀ 1
  have hM : 0 ≤ M := by positivity
  have hfb : ∀ u ∈ Ioi (0 : ℝ), |f u| ≤ M := fun u hu => (hM₀ u hu).trans (le_max_left _ _)
  have hdys := continuousOn_kimuraDysonTerm_and_bound hf_meas hM hfb
  have hsum_flow (u : ℝ) (hu : 0 ≤ u) (a b : Fin 3) :
      Summable (fun k : ℕ => s ^ k * kimuraDysonTerm f k u a b) := by
    have hmaj : Summable (fun k : ℕ =>
        Real.exp (-u) * ((|s| * (3 * M * u)) ^ k / (k.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (|s| * (3 * M * u))).mul_left (Real.exp (-u))
    refine Summable.of_norm_bounded (g := fun k =>
        Real.exp (-u) * ((|s| * (3 * M * u)) ^ k / (k.factorial : ℝ))) hmaj fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc
      |s| ^ k * |kimuraDysonTerm f k u a b|
          ≤ |s| ^ k * (Real.exp (-u) * ((3 * M * u) ^ k / (k.factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left ((hdys k).2 u hu a b) (by positivity)
      _ = Real.exp (-u) * ((|s| * (3 * M * u)) ^ k / (k.factorial : ℝ)) := by
            rw [mul_pow]; ring
  have hsplit : kimuraFlow f s w i j =
      kimuraNeutralSemigroup w i j +
        s * ∑' k : ℕ, s ^ k * kimuraDysonTerm f (k + 1) w i j := by
    unfold kimuraFlow
    rw [(hsum_flow w hw i j).tsum_eq_zero_add]
    simp only [pow_zero, one_mul, kimuraDysonTerm]
    congr 1
    rw [← tsum_mul_left]
    congr 1
    funext k
    rw [pow_succ']
    ring
  rw [hsplit]
  congr 1
  congr 1
  let G : ℕ → ℝ → ℝ := fun k u =>
    s ^ k * (Real.exp (kimuraRate i * u) * f u *
      ∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j)
  have hG_int (k : ℕ) : Integrable (G k) (volume.restrict (Ioc (0 : ℝ) w)) := by
    have hmeas_sum : AEStronglyMeasurable
        (fun u => ∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j)
        (volume.restrict (Ioc (0 : ℝ) w)) :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun m _ =>
        (((hdys k).1 m j).mono (fun u hu => hu.1.le)).aestronglyMeasurable measurableSet_Ioc
          |>.const_mul _
    have hmeas_G : AEStronglyMeasurable (G k) (volume.restrict (Ioc (0 : ℝ) w)) :=
      ((((by fun_prop : Continuous (fun u : ℝ => Real.exp (kimuraRate i * u))).measurable.mul
        hf_meas).aestronglyMeasurable).mul hmeas_sum).const_mul _
    let C : ℝ := |s| ^ k * Real.exp (kimuraRate i * w) * M * 3 *
      ((3 * M * w) ^ k / (k.factorial : ℝ))
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C)).mono' hmeas_G ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 ≤ u := hu.1.le
    rw [Real.norm_eq_abs]
    dsimp only [G]
    rw [abs_mul, abs_pow, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsum_le : |∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j| ≤
        3 * (Real.exp (-u) * ((3 * M * u) ^ k / (k.factorial : ℝ))) := by
      calc
        |∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j|
            ≤ ∑ m : Fin 3, |kimuraSelectionMat i m * kimuraDysonTerm f k u m j| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m : Fin 3, |kimuraSelectionMat i m| *
              (Real.exp (-u) * ((3 * M * u) ^ k / (k.factorial : ℝ))) := by
              refine Finset.sum_le_sum fun m _ => ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left ((hdys k).2 u hu0 m j) (abs_nonneg _)
        _ = (∑ m : Fin 3, |kimuraSelectionMat i m|) *
              (Real.exp (-u) * ((3 * M * u) ^ k / (k.factorial : ℝ))) := by rw [← Finset.sum_mul]
        _ ≤ 3 * (Real.exp (-u) * ((3 * M * u) ^ k / (k.factorial : ℝ))) :=
              mul_le_mul_of_nonneg_right (kimuraSelectionMat_row_sum_le i) (by positivity)
    have hexp_le : Real.exp (kimuraRate i * u) ≤ Real.exp (kimuraRate i * w) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 (by linarith [one_le_kimuraRate i]))
    have henu : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
    have hpow_le : (3 * M * u) ^ k ≤ (3 * M * w) ^ k :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hu.2 (by positivity)) k
    have hsum_le' : |∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j| ≤
        3 * ((3 * M * w) ^ k / (k.factorial : ℝ)) := by
      have hfac0 : 0 ≤ (3 * M * u) ^ k / (k.factorial : ℝ) := by positivity
      calc
        _ ≤ 3 * (Real.exp (-u) * ((3 * M * u) ^ k / (k.factorial : ℝ))) := hsum_le
        _ ≤ 3 * (1 * ((3 * M * w) ^ k / (k.factorial : ℝ))) := by gcongr
        _ = _ := by ring
    calc
      |s| ^ k * (Real.exp (kimuraRate i * u) * |f u| *
          |∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j|)
          ≤ |s| ^ k * (Real.exp (kimuraRate i * w) * M *
              (3 * ((3 * M * w) ^ k / (k.factorial : ℝ)))) := by
            gcongr
            exact hfb u hu.1
      _ = C := by dsimp [C]; ring
  have hG_summable : Summable (fun k : ℕ => ∫ u in Ioc (0 : ℝ) w, ‖G k u‖) := by
    have hmaj : Summable (fun k : ℕ =>
        (Real.exp (kimuraRate i * w) * M * 3 * w) *
          ((|s| * (3 * M * w)) ^ k / (k.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (|s| * (3 * M * w))).mul_left _
    refine hmaj.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) fun k => ?_
    let C : ℝ := |s| ^ k * Real.exp (kimuraRate i * w) * M * 3 *
      ((3 * M * w) ^ k / (k.factorial : ℝ))
    have hle : (∫ u in Ioc (0 : ℝ) w, ‖G k u‖) ≤ ∫ _ in Ioc (0 : ℝ) w, C := by
      apply MeasureTheory.setIntegral_mono_on (hG_int k).norm
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
      intro u hu
      have hu0 : 0 ≤ u := hu.1.le
      rw [Real.norm_eq_abs]
      dsimp only [G]
      rw [abs_mul, abs_pow, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hsum_le : |∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j| ≤
          3 * ((3 * M * w) ^ k / (k.factorial : ℝ)) := by
        have h1 : |∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j| ≤
            3 * (Real.exp (-u) * ((3 * M * u) ^ k / (k.factorial : ℝ))) := by
          calc
            |∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j|
                ≤ ∑ m : Fin 3, |kimuraSelectionMat i m * kimuraDysonTerm f k u m j| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ m : Fin 3, |kimuraSelectionMat i m| *
                  (Real.exp (-u) * ((3 * M * u) ^ k / (k.factorial : ℝ))) := by
                  refine Finset.sum_le_sum fun m _ => ?_
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_left ((hdys k).2 u hu0 m j) (abs_nonneg _)
            _ = (∑ m : Fin 3, |kimuraSelectionMat i m|) *
                  (Real.exp (-u) * ((3 * M * u) ^ k / (k.factorial : ℝ))) := by
                  rw [← Finset.sum_mul]
            _ ≤ 3 * (Real.exp (-u) * ((3 * M * u) ^ k / (k.factorial : ℝ))) :=
                  mul_le_mul_of_nonneg_right (kimuraSelectionMat_row_sum_le i) (by positivity)
        have henu : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
        have hpow_le : (3 * M * u) ^ k ≤ (3 * M * w) ^ k :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hu.2 (by positivity)) k
        have hfac0 : 0 ≤ (3 * M * u) ^ k / (k.factorial : ℝ) := by positivity
        calc
          _ ≤ 3 * (Real.exp (-u) * ((3 * M * u) ^ k / (k.factorial : ℝ))) := h1
          _ ≤ 3 * (1 * ((3 * M * w) ^ k / (k.factorial : ℝ))) := by gcongr
          _ = _ := by ring
      have hexp_le : Real.exp (kimuraRate i * u) ≤ Real.exp (kimuraRate i * w) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 (by linarith [one_le_kimuraRate i]))
      calc
        |s| ^ k * (Real.exp (kimuraRate i * u) * |f u| *
            |∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j|)
            ≤ |s| ^ k * (Real.exp (kimuraRate i * w) * M *
                (3 * ((3 * M * w) ^ k / (k.factorial : ℝ)))) := by
              gcongr
              exact hfb u hu.1
        _ = C := by dsimp [C]; ring
    calc
      (∫ u in Ioc (0 : ℝ) w, ‖G k u‖) ≤ ∫ _ in Ioc (0 : ℝ) w, C := hle
      _ = w * C := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hw, sub_zero]
      _ = (Real.exp (kimuraRate i * w) * M * 3 * w) *
            ((|s| * (3 * M * w)) ^ k / (k.factorial : ℝ)) := by
            dsimp [C]; rw [mul_pow]; ring
  have htsum_eq := MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_summable
  have hterm (k : ℕ) : s ^ k * kimuraDysonTerm f (k + 1) w i j =
      Real.exp (-kimuraRate i * w) * ∫ u in Ioc (0 : ℝ) w, G k u := by
    unfold kimuraDysonTerm
    dsimp only [G]
    rw [integral_const_mul]
    ring
  simp_rw [hterm, tsum_mul_left, htsum_eq]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  dsimp only [G, kimuraFlow]
  have h1 : (∑' k : ℕ, s ^ k * (Real.exp (kimuraRate i * u) * f u *
      ∑ m : Fin 3, kimuraSelectionMat i m * kimuraDysonTerm f k u m j)) =
      Real.exp (kimuraRate i * u) * f u *
        ∑' k : ℕ, ∑ m : Fin 3, kimuraSelectionMat i m * (s ^ k * kimuraDysonTerm f k u m j) := by
    rw [← tsum_mul_left]
    congr 1
    funext k
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [h1]
  congr 1
  rw [Summable.tsum_finsetSum (fun m _ => (hsum_flow u hu.1.le m j).mul_left _)]
  apply Finset.sum_congr rfl
  intro m _
  rw [tsum_mul_left]

private theorem selectedMomentMatrix_tsum_and_deriv {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, ∀ u ∈ Ioi (0 : ℝ), |f u| ≤ M) (i j : Fin 3) :
    HasDerivAt (fun s => selectedMomentMatrix f s i j)
      (∫ w in Ioi (0 : ℝ), f w * kimuraDysonTerm f 1 w i j) 0 := by
  obtain ⟨M₀, hM₀⟩ := hf_bdd
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := by positivity
  have hfb : ∀ u ∈ Ioi (0 : ℝ), |f u| ≤ M := fun u hu => (hM₀ u hu).trans (le_max_left _ _)
  have hdys := continuousOn_kimuraDysonTerm_and_bound hf_meas hM_pos.le hfb
  let A : ℕ → ℝ := fun k => ∫ w in Ioi (0 : ℝ), f w * kimuraDysonTerm f k w i j
  have hterm_int (k : ℕ) :
      IntegrableOn (fun w : ℝ => f w * kimuraDysonTerm f k w i j) (Ioi 0) := by
    have hmeas : AEStronglyMeasurable (fun w => f w * kimuraDysonTerm f k w i j)
        (volume.restrict (Ioi 0)) :=
      hf_meas.aestronglyMeasurable.mul
        (((hdys k).1 i j).mono Set.Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi)
    have hdom : IntegrableOn (fun w : ℝ =>
        (M * (3 * M) ^ k) * (Real.exp (-w) * (w ^ k / (k.factorial : ℝ)))) (Ioi 0) :=
      (integral_exp_neg_pow_div_factorial k).1.const_mul _
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |f w| * |kimuraDysonTerm f k w i j|
          ≤ M * (Real.exp (-w) * ((3 * M * w) ^ k / (k.factorial : ℝ))) :=
            mul_le_mul (hfb w hw) ((hdys k).2 w hw.le i j) (abs_nonneg _) hM_pos.le
      _ = (M * (3 * M) ^ k) * (Real.exp (-w) * (w ^ k / (k.factorial : ℝ))) := by
            rw [mul_pow]; ring
  have hA_bound (k : ℕ) : |A k| ≤ M * (3 * M) ^ k := by
    dsimp only [A]
    calc
      |∫ w in Ioi (0 : ℝ), f w * kimuraDysonTerm f k w i j|
          ≤ ∫ w in Ioi (0 : ℝ), |f w * kimuraDysonTerm f k w i j| := by
            simpa only [Real.norm_eq_abs] using
              MeasureTheory.norm_integral_le_integral_norm
                (μ := volume.restrict (Ioi (0 : ℝ)))
                (f := fun w => f w * kimuraDysonTerm f k w i j)
      _ ≤ ∫ w in Ioi (0 : ℝ),
            (M * (3 * M) ^ k) * (Real.exp (-w) * (w ^ k / (k.factorial : ℝ))) := by
            apply MeasureTheory.setIntegral_mono_on (hterm_int k).norm
              ((integral_exp_neg_pow_div_factorial k).1.const_mul _) measurableSet_Ioi
            intro w hw
            rw [Real.norm_eq_abs, abs_mul]
            calc
              |f w| * |kimuraDysonTerm f k w i j|
                  ≤ M * (Real.exp (-w) * ((3 * M * w) ^ k / (k.factorial : ℝ))) :=
                    mul_le_mul (hfb w hw) ((hdys k).2 w hw.le i j) (abs_nonneg _) hM_pos.le
              _ = _ := by rw [mul_pow]; ring
      _ = M * (3 * M) ^ k := by
            rw [integral_const_mul, (integral_exp_neg_pow_div_factorial k).2, mul_one]
  let r : ℝ := 1 / (6 * M)
  have hr_pos : 0 < r := by positivity
  have hseries (s : ℝ) (hs : |s| ≤ r) :
      selectedMomentMatrix f s i j = ∑' k : ℕ, s ^ k * A k := by
    have hq : |s| * (3 * M) ≤ 1 / 2 := by
      have : |s| * (3 * M) ≤ r * (3 * M) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      have hr3 : r * (3 * M) = 1 / 2 := by dsimp [r]; field_simp [hM_pos.ne']; ring
      linarith
    let H : ℕ → ℝ → ℝ := fun k w => s ^ k * (f w * kimuraDysonTerm f k w i j)
    have hH_int (k : ℕ) : Integrable (H k) (volume.restrict (Ioi (0 : ℝ))) :=
      (hterm_int k).const_mul (s ^ k)
    have hH_sum : Summable (fun k : ℕ => ∫ w in Ioi (0 : ℝ), ‖H k w‖) := by
      have hgeo : Summable (fun k : ℕ => M * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M
      refine hgeo.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) fun k => ?_
      have hle : (∫ w in Ioi (0 : ℝ), ‖H k w‖) ≤
          ∫ w in Ioi (0 : ℝ),
            (|s| ^ k * M * (3 * M) ^ k) * (Real.exp (-w) * (w ^ k / (k.factorial : ℝ))) := by
        apply MeasureTheory.setIntegral_mono_on (hH_int k).norm
          ((integral_exp_neg_pow_div_factorial k).1.const_mul _) measurableSet_Ioi
        intro w hw
        dsimp only [H]
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_mul]
        calc
          |s| ^ k * (|f w| * |kimuraDysonTerm f k w i j|)
              ≤ |s| ^ k * (M * (Real.exp (-w) * ((3 * M * w) ^ k / (k.factorial : ℝ)))) := by
                gcongr
                · exact hfb w hw
                · exact (hdys k).2 w hw.le i j
          _ = _ := by rw [mul_pow]; ring
      calc
        (∫ w in Ioi (0 : ℝ), ‖H k w‖)
            ≤ (|s| ^ k * M * (3 * M) ^ k) * 1 := by
              simpa only [integral_const_mul, (integral_exp_neg_pow_div_factorial k).2] using hle
        _ = M * (|s| * (3 * M)) ^ k := by rw [mul_pow]; ring
        _ ≤ M * (1 / 2 : ℝ) ^ k := by
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) hq k) hM_pos.le
    have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hH_int hH_sum
    unfold selectedMomentMatrix kimuraFlow
    have hcongr : (∫ w in Ioi (0 : ℝ), f w * ∑' k : ℕ, s ^ k * kimuraDysonTerm f k w i j) =
        ∫ w in Ioi (0 : ℝ), ∑' k : ℕ, H k w := by
      refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
      rw [← tsum_mul_left]
      congr 1
      funext k
      dsimp only [H]
      ring
    rw [hcongr, ← hswap]
    congr 1
    funext k
    dsimp only [H, A]
    rw [integral_const_mul]
  have hval0 : selectedMomentMatrix f 0 i j = A 0 := by
    rw [hseries 0 (by simp [hr_pos.le])]
    rw [tsum_eq_single 0]
    · simp
    · intro k hk
      simp [zero_pow hk]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let C : ℝ := 2 * M * (3 * M) ^ 2
  have hbound : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      |s⁻¹ • (selectedMomentMatrix f s i j - selectedMomentMatrix f 0 i j) - A 1| ≤ C * |s| := by
    have hmem : Metric.ball (0 : ℝ) r ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hr_pos
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s hs hs0
    have hs_le : |s| ≤ r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      exact hs.le
    have hq : |s| * (3 * M) ≤ 1 / 2 := by
      have : |s| * (3 * M) ≤ r * (3 * M) :=
        mul_le_mul_of_nonneg_right hs_le (by positivity)
      have hr3 : r * (3 * M) = 1 / 2 := by dsimp [r]; field_simp [hM_pos.ne']; ring
      linarith
    have hsum_all : Summable (fun k : ℕ => s ^ k * A k) := by
      have hgeo : Summable (fun k : ℕ => M * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M
      refine Summable.of_norm_bounded (g := fun k => M * (1 / 2 : ℝ) ^ k) hgeo fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      calc
        |s| ^ k * |A k| ≤ |s| ^ k * (M * (3 * M) ^ k) :=
          mul_le_mul_of_nonneg_left (hA_bound k) (by positivity)
        _ = M * (|s| * (3 * M)) ^ k := by rw [mul_pow]; ring
        _ ≤ M * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq k) hM_pos.le
    have hsplit2 : (∑' k : ℕ, s ^ k * A k) =
        A 0 + s * A 1 + ∑' m : ℕ, s ^ (m + 2) * A (m + 2) := by
      rw [hsum_all.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum_all).tsum_eq_zero_add]
      simp only [pow_zero, one_mul, zero_add, pow_one, Nat.add_assoc]
      ring_nf
    have hdiff : selectedMomentMatrix f s i j - selectedMomentMatrix f 0 i j - s * A 1 =
        s ^ 2 * ∑' m : ℕ, s ^ m * A (m + 2) := by
      rw [hseries s hs_le, hval0, hsplit2]
      have hfac : (∑' m : ℕ, s ^ (m + 2) * A (m + 2)) =
          s ^ 2 * ∑' m : ℕ, s ^ m * A (m + 2) := by
        rw [← tsum_mul_left]
        congr 1
        funext m
        rw [pow_add]
        ring
      linarith [hfac]
    have hslope_eq : s⁻¹ • (selectedMomentMatrix f s i j - selectedMomentMatrix f 0 i j) - A 1 =
        s * ∑' m : ℕ, s ^ m * A (m + 2) := by
      have hsne : s ≠ 0 := hs0
      rw [smul_eq_mul]
      have h1 : s⁻¹ * (selectedMomentMatrix f s i j - selectedMomentMatrix f 0 i j) - A 1 =
          s⁻¹ * (selectedMomentMatrix f s i j - selectedMomentMatrix f 0 i j - s * A 1) := by
        field_simp [hsne]
      rw [h1, hdiff]
      field_simp [hsne]
    rw [hslope_eq, abs_mul]
    have htail_le : |∑' m : ℕ, s ^ m * A (m + 2)| ≤ C := by
      have hgeo : Summable (fun m : ℕ => (M * (3 * M) ^ 2) * (1 / 2 : ℝ) ^ m) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hterm_le (m : ℕ) : ‖s ^ m * A (m + 2)‖ ≤ (M * (3 * M) ^ 2) * (1 / 2 : ℝ) ^ m := by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        calc
          |s| ^ m * |A (m + 2)| ≤ |s| ^ m * (M * (3 * M) ^ (m + 2)) :=
            mul_le_mul_of_nonneg_left (hA_bound (m + 2)) (by positivity)
          _ = (M * (3 * M) ^ 2) * (|s| * (3 * M)) ^ m := by rw [pow_add, mul_pow]; ring
          _ ≤ (M * (3 * M) ^ 2) * (1 / 2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq m) (by positivity)
      have hsum_m : Summable (fun m : ℕ => ‖s ^ m * A (m + 2)‖) :=
        hgeo.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
      have hnorm_tsum : ‖∑' m : ℕ, s ^ m * A (m + 2)‖ ≤ ∑' m : ℕ, ‖s ^ m * A (m + 2)‖ :=
        norm_tsum_le_tsum_norm hsum_m
      have hgeo_val : (∑' m : ℕ, (M * (3 * M) ^ 2) * (1 / 2 : ℝ) ^ m) = C := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        dsimp [C]
        ring
      calc
        |∑' m : ℕ, s ^ m * A (m + 2)| = ‖∑' m : ℕ, s ^ m * A (m + 2)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' m : ℕ, ‖s ^ m * A (m + 2)‖ := hnorm_tsum
        _ ≤ ∑' m : ℕ, (M * (3 * M) ^ 2) * (1 / 2 : ℝ) ^ m := hsum_m.tsum_le_tsum hterm_le hgeo
        _ = C := hgeo_val
    calc
      |s| * |∑' m : ℕ, s ^ m * A (m + 2)| ≤ |s| * C :=
        mul_le_mul_of_nonneg_left htail_le (abs_nonneg _)
      _ = C * |s| := mul_comm _ _
  have hlim0 : Tendsto (fun s : ℝ => C * |s|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ => C * |s|) (𝓝 (0 : ℝ)) (𝓝 (C * |0|)) :=
      (continuous_const.mul continuous_abs).continuousAt.tendsto
    simpa only [abs_zero, mul_zero] using h0.mono_left nhdsWithin_le_nhds
  rw [← tendsto_sub_nhds_zero_iff]
  simp only [zero_add]
  exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hbound) hlim0

private theorem kimuraDysonTerm_one_integral_eq {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, ∀ u ∈ Ioi (0 : ℝ), |f u| ≤ M) (i j : Fin 3) :
    (∫ w in Ioi (0 : ℝ), f w * kimuraDysonTerm f 1 w i j) =
      kimuraSelectionMat i j *
        doubletonNestedIntegral f (kimuraRate i - kimuraRate j) (kimuraRate i) := by
  obtain ⟨M₀, hM₀⟩ := hf_bdd
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := by positivity
  have hfb : ∀ u ∈ Ioi (0 : ℝ), |f u| ≤ M := fun u hu => (hM₀ u hu).trans (le_max_left _ _)
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let K : ℝ → ℝ → ℝ := fun w u =>
    if u < w then
      f w * f u * Real.exp (-kimuraRate i * w) * Real.exp ((kimuraRate i - kimuraRate j) * u)
    else 0
  have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      measurableSet_lt measurable_snd measurable_fst
    have hmeas : Measurable (Function.uncurry K) := by
      refine Measurable.ite hset ?_ measurable_const
      exact (((hf_meas.comp measurable_fst).mul (hf_meas.comp measurable_snd)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).measurable).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).measurable
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, MeasureTheory.lintegral_prod _ hmeas.enorm.aemeasurable]
    have hrow (w : ℝ) (hw : 0 < w) :
        (∫⁻ u, ‖Function.uncurry K (w, u)‖ₑ ∂μ) ≤
          ENNReal.ofReal (M ^ 2 * (Real.exp (-w) * w)) := by
      have hpt (u : ℝ) (hu : 0 < u) :
          ‖Function.uncurry K (w, u)‖ₑ ≤
            (Ioo (0 : ℝ) w).indicator (fun _ => ENNReal.ofReal (M ^ 2 * Real.exp (-w))) u := by
        dsimp only [Function.uncurry, K]
        by_cases huw : u < w
        · simp only [huw, ↓reduceIte, Set.indicator_of_mem (show u ∈ Ioo (0 : ℝ) w from ⟨hu, huw⟩)]
          rw [← ofReal_norm, Real.norm_eq_abs]
          apply ENNReal.ofReal_le_ofReal
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
          have hexp : Real.exp (-kimuraRate i * w) * Real.exp ((kimuraRate i - kimuraRate j) * u) ≤
              Real.exp (-w) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hri : 1 ≤ kimuraRate i := one_le_kimuraRate i
            have hrj : 1 ≤ kimuraRate j := one_le_kimuraRate j
            nlinarith
          calc
            |f w| * |f u| * Real.exp (-kimuraRate i * w) *
                Real.exp ((kimuraRate i - kimuraRate j) * u)
                = (|f w| * |f u|) *
                    (Real.exp (-kimuraRate i * w) *
                      Real.exp ((kimuraRate i - kimuraRate j) * u)) := by ring
            _ ≤ (M * M) * Real.exp (-w) :=
                  mul_le_mul (mul_le_mul (hfb w hw) (hfb u hu) (abs_nonneg _) hM_pos.le)
                    hexp (by positivity) (by positivity)
            _ = M ^ 2 * Real.exp (-w) := by ring
        · simp only [huw, ↓reduceIte, enorm_zero, zero_le]
      calc
        (∫⁻ u, ‖Function.uncurry K (w, u)‖ₑ ∂μ)
            ≤ ∫⁻ u, (Ioo (0 : ℝ) w).indicator
                (fun _ => ENNReal.ofReal (M ^ 2 * Real.exp (-w))) u ∂μ := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
              exact hpt u hu
        _ = ENNReal.ofReal (M ^ 2 * Real.exp (-w)) * μ (Ioo 0 w) := by
              rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const]
        _ = ENNReal.ofReal (M ^ 2 * (Real.exp (-w) * w)) := by
              have hvol : μ (Ioo 0 w) = ENNReal.ofReal w := by
                dsimp [μ]
                rw [Measure.restrict_apply measurableSet_Ioo,
                  Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self, Real.volume_Ioo, sub_zero]
              rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              ring
    have htot :
        (∫⁻ w, ∫⁻ u, ‖Function.uncurry K (w, u)‖ₑ ∂μ ∂μ) ≤
          ∫⁻ w, ENNReal.ofReal (M ^ 2 * (Real.exp (-w) * w)) ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      exact hrow w hw
    refine htot.trans_lt ?_
    have hint1 : IntegrableOn (fun w : ℝ => M ^ 2 * (Real.exp (-w) * w)) (Ioi 0) :=
      IntegrableOn.congr_fun ((integral_exp_neg_pow_div_factorial 1).1.const_mul (M ^ 2))
        (fun w _ => by simp) measurableSet_Ioi
    have hfin := hint1.hasFiniteIntegral
    rw [HasFiniteIntegral] at hfin
    convert hfin using 1
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by have := hw.le; positivity)]
  have hswap := MeasureTheory.integral_integral_swap hK_int
  have hlhs :
      (∫ w in Ioi (0 : ℝ), f w * kimuraDysonTerm f 1 w i j) =
        kimuraSelectionMat i j * ∫ w, ∫ u, K w u ∂μ ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    dsimp only [kimuraDysonTerm]
    have hinner :
        (∫ u in Ioc (0 : ℝ) w,
          Real.exp (kimuraRate i * u) * f u *
            ∑ m : Fin 3, kimuraSelectionMat i m * kimuraNeutralSemigroup u m j) =
          kimuraSelectionMat i j *
            ∫ u in Ioc (0 : ℝ) w,
              f u * Real.exp ((kimuraRate i - kimuraRate j) * u) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
      have hsum : (∑ m : Fin 3, kimuraSelectionMat i m * kimuraNeutralSemigroup u m j) =
          kimuraSelectionMat i j * Real.exp (-kimuraRate j * u) := by
        rw [Finset.sum_eq_single j]
        · simp [kimuraNeutralSemigroup]
        · intro m _ hm
          simp [kimuraNeutralSemigroup, hm]
        · intro hnot
          exact absurd (Finset.mem_univ j) hnot
      rw [hsum]
      have hexp : Real.exp (kimuraRate i * u) * Real.exp (-kimuraRate j * u) =
          Real.exp ((kimuraRate i - kimuraRate j) * u) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        Real.exp (kimuraRate i * u) * f u *
            (kimuraSelectionMat i j * Real.exp (-kimuraRate j * u))
            = kimuraSelectionMat i j * (f u *
                (Real.exp (kimuraRate i * u) * Real.exp (-kimuraRate j * u))) := by ring
        _ = kimuraSelectionMat i j * (f u * Real.exp ((kimuraRate i - kimuraRate j) * u)) := by
              rw [hexp]
    rw [hinner]
    have hKrow :
        (∫ u, K w u ∂μ) =
          f w * Real.exp (-kimuraRate i * w) *
            ∫ u in Ioc (0 : ℝ) w, f u * Real.exp ((kimuraRate i - kimuraRate j) * u) := by
      rw [← integral_const_mul]
      have hIoo : (∫ u, K w u ∂μ) = ∫ u in Ioo (0 : ℝ) w,
          f w * Real.exp (-kimuraRate i * w) *
            (f u * Real.exp ((kimuraRate i - kimuraRate j) * u)) := by
        dsimp only [μ]
        have hind : (∫ u in Ioi (0 : ℝ), K w u) =
            ∫ u in Ioi (0 : ℝ), (Iio w).indicator (fun u =>
              f w * Real.exp (-kimuraRate i * w) *
                (f u * Real.exp ((kimuraRate i - kimuraRate j) * u))) u := by
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
          dsimp only [K]
          by_cases huw : u < w
          · simp only [huw, ↓reduceIte, Set.indicator_of_mem (show u ∈ Iio w from huw)]
            ring
          · simp only [huw, ↓reduceIte, Set.indicator_of_notMem (show u ∉ Iio w from huw)]
        rw [hind, setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio]
      rw [hIoo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [hKrow]
    ring
  have hrhs :
      (∫ u, ∫ w, K w u ∂μ ∂μ) =
        doubletonNestedIntegral f (kimuraRate i - kimuraRate j) (kimuraRate i) := by
    unfold doubletonNestedIntegral
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [← integral_const_mul]
    dsimp only [μ]
    have hind : (∫ w in Ioi (0 : ℝ), K w u) =
        ∫ w in Ioi (0 : ℝ), (Ioi u).indicator (fun w =>
          f u * Real.exp ((kimuraRate i - kimuraRate j) * u) *
            (f w * Real.exp (-kimuraRate i * w))) w := by
      refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
      dsimp only [K]
      by_cases huw : u < w
      · simp only [huw, ↓reduceIte, Set.indicator_of_mem (show w ∈ Ioi u from huw)]
        ring
      · simp only [huw, ↓reduceIte, Set.indicator_of_notMem (show w ∉ Ioi u from huw)]
    rw [hind, setIntegral_indicator measurableSet_Ioi]
    have hinter : Ioi (0 : ℝ) ∩ Ioi u = Ioi u :=
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hu.le)
    rw [hinter]
  rw [hlhs, hswap, hrhs]

private theorem selectedMomentMatrix_zero (f : ℝ → ℝ) (i j : Fin 3) :
    selectedMomentMatrix f 0 i j =
      if i = j then clockLaplaceFn f (kimuraRate i) else 0 := by
  unfold selectedMomentMatrix kimuraFlow
  have hflow (w : ℝ) : (∑' k : ℕ, (0 : ℝ) ^ k * kimuraDysonTerm f k w i j) =
      kimuraNeutralSemigroup w i j := by
    rw [tsum_eq_single 0]
    · simp [kimuraDysonTerm]
    · intro k hk
      simp [zero_pow hk]
  simp_rw [hflow]
  unfold kimuraNeutralSemigroup
  split_ifs with hij
  · unfold clockLaplaceFn
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ => mul_comm _ _
  · simp

theorem selectedSingletonSfs_zero (f : ℝ → ℝ) :
    selectedSingletonSfs f 0 = (3 / 2 : ℝ) * (clockLaplaceFn f 1 + clockLaplaceFn f 3) := by
  unfold selectedSingletonSfs selectedModeExpect
  simp only [Fin.sum_univ_three, selectedMomentMatrix_zero, kimuraModeDerivZero, kimuraRate,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num
  ring

theorem selectedDoubletonSfs_zero (f : ℝ → ℝ) :
    selectedDoubletonSfs f 0 = (3 / 2 : ℝ) * (clockLaplaceFn f 1 - clockLaplaceFn f 3) := by
  unfold selectedDoubletonSfs selectedModeExpect
  simp only [Fin.sum_univ_three, selectedMomentMatrix_zero, kimuraModeDerivZero, kimuraRate,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num
  ring

theorem selectedDoubletonProportion_hasDerivAt_zero {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ u ∈ Ioi (0 : ℝ), |f u| ≤ M)
    (hf_F1 : clockLaplaceFn f 1 ≠ 0) :
    HasDerivAt (selectedDoubletonProportion f)
      (doubletonFirstOrderForm f / (2 * (clockLaplaceFn f 1) ^ 2)) 0 := by
  have hM_deriv (i j : Fin 3) :
      HasDerivAt (fun s => selectedMomentMatrix f s i j)
        (kimuraSelectionMat i j *
          doubletonNestedIntegral f (kimuraRate i - kimuraRate j) (kimuraRate i)) 0 := by
    rw [← kimuraDysonTerm_one_integral_eq hf_meas hf_bdd i j]
    exact selectedMomentMatrix_tsum_and_deriv hf_meas hf_bdd i j
  have hmode_deriv (c : Fin 3 → ℝ) :
      HasDerivAt (fun s => selectedModeExpect f s c)
        (∑ i : Fin 3, ∑ j : Fin 3,
          kimuraModeDerivZero i *
            (kimuraSelectionMat i j *
              doubletonNestedIntegral f (kimuraRate i - kimuraRate j) (kimuraRate i)) * c j) 0 := by
    unfold selectedModeExpect
    refine HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ?_
    refine HasDerivAt.fun_sum (u := Finset.univ) fun j _ => ?_
    exact ((hM_deriv i j).const_mul (kimuraModeDerivZero i)).mul_const (c j)
  have h1 : HasDerivAt (selectedSingletonSfs f)
      ((3 / 2 : ℝ) * doubletonNestedIntegral f 2 3 -
        (3 / 10 : ℝ) * doubletonNestedIntegral f (-2) 1 +
        (9 / 5 : ℝ) * doubletonNestedIntegral f 3 6) 0 := by
    unfold selectedSingletonSfs
    convert hmode_deriv ![3 / 2, -3, 0] using 1
    simp only [Fin.sum_univ_three, kimuraModeDerivZero, kimuraSelectionMat, kimuraRate,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
    ring
  have h2 : HasDerivAt (selectedDoubletonSfs f)
      ((3 / 2 : ℝ) * doubletonNestedIntegral f 2 3 +
        (3 / 10 : ℝ) * doubletonNestedIntegral f (-2) 1 -
        (9 / 5 : ℝ) * doubletonNestedIntegral f 3 6) 0 := by
    unfold selectedDoubletonSfs
    convert hmode_deriv ![3 / 2, 3, 0] using 1
    simp only [Fin.sum_univ_three, kimuraModeDerivZero, kimuraSelectionMat, kimuraRate,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
    ring
  have htot : HasDerivAt (fun s => selectedSingletonSfs f s + selectedDoubletonSfs f s)
      (3 * doubletonNestedIntegral f 2 3) 0 := by
    convert h1.add h2 using 1
    ring
  have htot0 : selectedSingletonSfs f 0 + selectedDoubletonSfs f 0 = 3 * clockLaplaceFn f 1 := by
    rw [selectedSingletonSfs_zero, selectedDoubletonSfs_zero]
    ring
  have hden_ne : selectedSingletonSfs f 0 + selectedDoubletonSfs f 0 ≠ 0 := by
    rw [htot0]
    exact mul_ne_zero (by norm_num) hf_F1
  have hdiv := h2.div htot hden_ne
  unfold selectedDoubletonProportion
  convert hdiv using 1
  rw [htot0, selectedDoubletonSfs_zero]
  unfold doubletonFirstOrderForm
  field_simp [hf_F1]
  ring

theorem doubletonFirstOrderForm_eq_deriv_at_zero {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ u ∈ Ioi (0 : ℝ), |f u| ≤ M)
    (hf_F1 : clockLaplaceFn f 1 ≠ 0) :
    HasDerivAt (selectedDoubletonFunctional f) (doubletonFirstOrderForm f) 0 := by
  have h := (selectedDoubletonProportion_hasDerivAt_zero hf_meas hf_bdd hf_F1).const_mul
    (2 * (clockLaplaceFn f 1) ^ 2)
  unfold selectedDoubletonFunctional
  convert h using 1
  have hden : 2 * (clockLaplaceFn f 1) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 hf_F1)
  field_simp [hden]

theorem selectedDoubleton_const_one_and_reversal_deriv :
    HasDerivAt (selectedDoubletonFunctional (fun _ => 1)) (1 / 9) 0 ∧
    HasDerivAt (selectedDoubletonProportion (fun _ => 1)) (1 / 18) 0 ∧
    (∃ d : ℝ, d < 0 ∧ HasDerivAt (selectedDoubletonFunctional doubletonReversalHistory) d 0) ∧
    (∃ p : ℝ, p < 0 ∧ HasDerivAt (selectedDoubletonProportion doubletonReversalHistory) p 0) := by
  have hF1_one : clockLaplaceFn (fun _ => 1) 1 = 1 := by
    unfold clockLaplaceFn
    simp only [mul_one, integral_exp_neg_mul_Ioi zero_lt_one 0, mul_zero, Real.exp_zero, div_one]
  have h1_fun : HasDerivAt (selectedDoubletonFunctional (fun _ => 1)) (1 / 9) 0 := by
    rw [← doubletonFirstOrderForm_const_one]
    exact doubletonFirstOrderForm_eq_deriv_at_zero measurable_const
      ⟨1, fun _ _ => by norm_num⟩ (by rw [hF1_one]; norm_num)
  have h1_prop : HasDerivAt (selectedDoubletonProportion (fun _ => 1)) (1 / 18) 0 := by
    have h := selectedDoubletonProportion_hasDerivAt_zero (f := fun _ => 1) measurable_const
      ⟨1, fun _ _ => by norm_num⟩ (by rw [hF1_one]; norm_num)
    rw [doubletonFirstOrderForm_const_one, hF1_one] at h
    convert h using 1
    norm_num
  have hrev_meas : Measurable doubletonReversalHistory := by
    unfold doubletonReversalHistory
    exact measurable_const.ite measurableSet_Iio
      (measurable_const.ite measurableSet_Iio measurable_const)
  have hrev_bdd : ∃ M : ℝ, ∀ u ∈ Ioi (0 : ℝ), |doubletonReversalHistory u| ≤ M := by
    refine ⟨10000, fun u _ => ?_⟩
    unfold doubletonReversalHistory
    split_ifs <;> norm_num
  have hrev_F1_pos : 0 < clockLaplaceFn doubletonReversalHistory 1 := by
    let t₁ : ℝ := -Real.log (99 / 100)
    let t₂ : ℝ := -Real.log (1 / 3)
    have ht₁ : 0 < t₁ := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
    have ht₁₂ : t₁ < t₂ := neg_lt_neg (Real.log_lt_log (by norm_num) (by norm_num))
    have hrev : doubletonReversalHistory = threeEpochStep t₁ t₂ 10000 1 20 := rfl
    rw [hrev, clockLaplaceFn_threeEpochStep ht₁ ht₁₂ zero_lt_one]
    have e1 : Real.exp (-1 * t₁) = (99 / 100 : ℝ) := by
      simpa [t₁] using exp_neg_mul_neg_log (p := 99 / 100) (by norm_num) 1
    have e2 : Real.exp (-1 * t₂) = (1 / 3 : ℝ) := by
      simpa [t₂] using exp_neg_mul_neg_log (p := 1 / 3) (by norm_num) 1
    rw [e1, e2]
    norm_num
  refine ⟨h1_fun, h1_prop,
    ⟨doubletonFirstOrderForm doubletonReversalHistory, doubletonFirstOrderForm_reversal_neg,
      doubletonFirstOrderForm_eq_deriv_at_zero hrev_meas hrev_bdd hrev_F1_pos.ne'⟩,
    ⟨doubletonFirstOrderForm doubletonReversalHistory /
        (2 * (clockLaplaceFn doubletonReversalHistory 1) ^ 2),
      div_neg_of_neg_of_pos doubletonFirstOrderForm_reversal_neg (by positivity),
      selectedDoubletonProportion_hasDerivAt_zero hrev_meas hrev_bdd hrev_F1_pos.ne'⟩⟩

end Rhone.Statistics.DistributionOfFitnessEffects
