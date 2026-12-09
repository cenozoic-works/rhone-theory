/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Order.IntermediateValue
public import Rhone.Coalescent.Structured.IslandPairSurvivalRecovery
public import Rhone.Statistics.FourLineageCoalescentChains
public import Rhone.Statistics.ObservationChannel.MeasureChannel
public import Rhone.Statistics.SelectionInference.TwoTimeWrightFisher
public import Rhone.Statistics.FoldedCounts.DurationSwap
public import Rhone.Statistics.Identifiability.GenicSfs.FourSfsFolded
public import Rhone.Statistics.PairObservationChannel.Law

/-! # Real Biological Observation Channels, Strict Splits, and Cost-Optimal Measurement Oracles -/

@[expose] public section
noncomputable section

namespace Rhone.Statistics.ObservationChannel.MeasurementDesign

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory
open Rhone.Coalescent
open Rhone.Coalescent.IslandPairSurvivalRecovery
open Rhone.Statistics.ObservationChannel
open Rhone.Statistics.FourLineageCoalescentChains
open Rhone.Statistics.SelectionInference.TwoTimeTests
open Rhone.Statistics.SelectionInference.TwoTimeWrightFisher
open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.FoldedCounts
open Rhone.Statistics.Identifiability
open Rhone.Statistics.PairObservationChannel

lemma tvMeasure_pos_of_ne {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hne : μ ≠ ν) : 0 < tvMeasure μ ν :=
  lt_of_le_of_ne (tvMeasure_nonneg μ ν)
    (fun h => hne ((tvMeasure_eq_zero_iff μ ν).mp h.symm))

lemma measureRefines_of_detPushforward {M X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (Φ₁ : ObsChannel M X) (Φ₂ : ObsChannel M Y) (f : X → Y)
    (h : ∀ m, detPushforward (Φ₁.law m) f = Φ₂.law m) :
    MeasureRefines Φ₁.toMeasureChannel Φ₂.toMeasureChannel :=
  (refines_iff_measureRefines Φ₁ Φ₂).mp ⟨detKernel f, h⟩

inductive FourSfsModel
  | neutralEpoch (K : ℕ) (c a : ℕ → ℝ) (h : IsEpochSchedule K c a)
  | genicPrf (s : ℝ)

def fourSfsRawBin : FourSfsModel → ℕ → ℝ
  | .neutralEpoch K c a _, i =>
      ∫ x, markedKingmanSfs 4 i x ∂variableSizeMarkedLaw 4 (piecewiseSize K c a) 1
  | .genicPrf s, i => genicPrfBin s 4 i

private lemma neutralEpoch_four_bin_pos {K : ℕ} {c a : ℕ → ℝ} (h : IsEpochSchedule K c a) :
    0 < (∫ x, markedKingmanSfs 4 1 x ∂variableSizeMarkedLaw 4 (piecewiseSize K c a) 1) ∧
    0 < (∫ x, markedKingmanSfs 4 2 x ∂variableSizeMarkedLaw 4 (piecewiseSize K c a) 1) ∧
    0 < (∫ x, markedKingmanSfs 4 3 x ∂variableSizeMarkedLaw 4 (piecewiseSize K c a) 1) := by
  have hint : IntegrableOn (fun t => Real.exp (-cumIntensity (piecewiseSize K c a) t))
      (Set.Ioi 0) := by
    simpa only [one_mul] using (integral_exp_neg_cumIntensity_piecewiseSize h
      (show (0 : ℝ) < 1 by norm_num)).1
  obtain ⟨H₁, H₂, H₃⟩ := variableSizeMarkedLaw_four_bin_formulas (isSizeFunction_piecewiseSize h)
    hint 1
  simp only [NNReal.coe_one, one_mul] at H₁ H₂ H₃
  obtain ⟨hA, q, hq0, hq1, hBq, hCq, hCB⟩ :=
    neutral_four_clock_strict_moments (isSizeFunction_piecewiseSize h) hint
  set A := clockLaplace (piecewiseSize K c a) 1
  set B := clockLaplace (piecewiseSize K c a) 3
  set C := clockLaplace (piecewiseSize K c a) 6
  have hBA : B < A := by
    rw [hBq]
    have hq2 : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
    simpa only [mul_one] using mul_lt_mul_of_pos_left hq2 hA
  have hCA : C < A := hCB.trans hBA
  have hC : 0 < C := (by positivity : 0 < A * q ^ 5).trans hCq
  have hB : 0 < B := hC.trans hCB
  have hpoly : 0 < A * (1 - q) ^ 2 * (2 * q ^ 3 + 4 * q ^ 2 + 6 * q + 3) := by
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    positivity
  have hid : 3 * A - 5 * (A * q ^ 2) + 2 * (A * q ^ 5) =
      A * (1 - q) ^ 2 * (2 * q ^ 3 + 4 * q ^ 2 + 6 * q + 3) := by ring
  rw [H₁, H₂, H₃]
  refine ⟨by linarith, by linarith, ?_⟩
  have h5 : 0 < 3 * A - 5 * B + 2 * C := by rw [hBq]; linarith
  linarith

private lemma genicPrfBin_four_pos (s : ℝ) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    0 < genicPrfBin s 4 i := by
  unfold genicPrfBin
  have hch : (0 : ℝ) < (Nat.choose 4 i : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : i ≤ 4)
  apply mul_pos hch
  let W : ℝ → ℝ := fun x =>
    if s = 0 then 1 - x else (1 - Real.exp (-s * (1 - x))) / (1 - Real.exp (-s))
  have hWcont : Continuous W := by
    by_cases hs : s = 0
    · simp only [W, hs, ↓reduceIte]; fun_prop
    · simp only [W, hs, ↓reduceIte]; fun_prop
  have hWnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ W x := by
    intro x hx
    dsimp only [W]
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · have hne : s ≠ 0 := ne_of_lt hs
      simp only [hne, ↓reduceIte]
      have hden : 1 - Real.exp (-s) < 0 :=
        sub_neg.mpr (Real.one_lt_exp_iff.mpr (by linarith))
      have hnum : 1 - Real.exp (-s * (1 - x)) ≤ 0 := by
        have harg : 0 ≤ -s * (1 - x) := mul_nonneg (by linarith) (sub_nonneg.mpr hx.2)
        linarith [Real.one_le_exp harg]
      exact div_nonneg_of_nonpos hnum hden.le
    · simp only [↓reduceIte]; linarith [hx.2]
    · have hne : s ≠ 0 := ne_of_gt hs
      simp only [hne, ↓reduceIte]
      have hden : 0 < 1 - Real.exp (-s) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      have hnum : 0 ≤ 1 - Real.exp (-s * (1 - x)) := by
        have harg : -s * (1 - x) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hx.2)
        linarith [Real.exp_le_one_iff.mpr harg]
      exact div_nonneg hnum hden.le
  have hWmid : 0 < W (1 / 2) := by
    dsimp only [W]
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · have hne : s ≠ 0 := ne_of_lt hs
      simp only [hne, ↓reduceIte]
      have hden : 1 - Real.exp (-s) < 0 :=
        sub_neg.mpr (Real.one_lt_exp_iff.mpr (by linarith))
      have hnum : 1 - Real.exp (-s * (1 - 1 / 2)) < 0 :=
        sub_neg.mpr (Real.one_lt_exp_iff.mpr (by linarith))
      exact div_pos_of_neg_of_neg hnum hden
    · simp only [↓reduceIte]; norm_num
    · have hne : s ≠ 0 := ne_of_gt hs
      simp only [hne, ↓reduceIte]
      have hden : 0 < 1 - Real.exp (-s) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      have hnum : 0 < 1 - Real.exp (-s * (1 - 1 / 2)) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      exact div_pos hnum hden
  change 0 < ∫ x in (0 : ℝ)..1, x ^ (i - 1) * (1 - x) ^ (4 - i - 1) * W x
  apply intervalIntegral.integral_pos (by norm_num)
  · exact ((continuous_id.pow _).mul ((continuous_const.sub continuous_id).pow _)).mul
      hWcont |>.continuousOn
  · intro x hx
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have hW0 := hWnn x ⟨hx.1.le, hx.2⟩
    have hx0 : 0 ≤ x := hx.1.le
    positivity
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    positivity

lemma fourSfsRawBin_pos (m : FourSfsModel) :
    0 < fourSfsRawBin m 1 ∧ 0 < fourSfsRawBin m 2 ∧ 0 < fourSfsRawBin m 3 := by
  cases m with
  | neutralEpoch K c a h => exact neutralEpoch_four_bin_pos h
  | genicPrf s =>
    exact ⟨genicPrfBin_four_pos s (by omega) (by omega),
      genicPrfBin_four_pos s (by omega) (by omega),
      genicPrfBin_four_pos s (by omega) (by omega)⟩

def fourSfsTotal (m : FourSfsModel) : ℝ :=
  fourSfsRawBin m 1 + fourSfsRawBin m 2 + fourSfsRawBin m 3

lemma fourSfsTotal_pos (m : FourSfsModel) : 0 < fourSfsTotal m := by
  rcases fourSfsRawBin_pos m with ⟨h1, h2, h3⟩
  unfold fourSfsTotal
  linarith

def fourSfsUnfoldedLaw (m : FourSfsModel) : Law (Fin 3) where
  mass := fun k => fourSfsRawBin m (k.1 + 1) / fourSfsTotal m
  nonneg := fun k => by
    have htot := fourSfsTotal_pos m
    rcases fourSfsRawBin_pos m with ⟨h1, h2, h3⟩
    fin_cases k
    · exact div_nonneg h1.le htot.le
    · exact div_nonneg h2.le htot.le
    · exact div_nonneg h3.le htot.le
  total := by
    rw [Fin.sum_univ_three]
    have htot : fourSfsTotal m ≠ 0 := ne_of_gt (fourSfsTotal_pos m)
    change fourSfsRawBin m 1 / fourSfsTotal m + fourSfsRawBin m 2 / fourSfsTotal m +
      fourSfsRawBin m 3 / fourSfsTotal m = 1
    unfold fourSfsTotal at htot ⊢
    field_simp [htot]

def foldFour (k : Fin 3) : Fin 2 :=
  if k = 1 then 1 else 0

def fourSfsFoldedLaw (m : FourSfsModel) : Law (Fin 2) :=
  detPushforward (fourSfsUnfoldedLaw m) foldFour

def realFourSfsUnfoldedObs : ObsChannel FourSfsModel (Fin 3) where
  law := fourSfsUnfoldedLaw

def realFourSfsFoldedObs : ObsChannel FourSfsModel (Fin 2) where
  law := fourSfsFoldedLaw

def realFourSfsUnfoldedChannel : MeasureObsChannel FourSfsModel (Fin 3) :=
  realFourSfsUnfoldedObs.toMeasureChannel

def realFourSfsFoldedChannel : MeasureObsChannel FourSfsModel (Fin 2) :=
  realFourSfsFoldedObs.toMeasureChannel

theorem realFourSfsUnfolded_refines_folded :
    MeasureRefines realFourSfsUnfoldedChannel realFourSfsFoldedChannel :=
  measureRefines_of_detPushforward realFourSfsUnfoldedObs realFourSfsFoldedObs foldFour
    (fun _ => rfl)

lemma fourSfsFoldedLaw_mass_zero (m : FourSfsModel) :
    (fourSfsFoldedLaw m).mass 0 =
    (fourSfsRawBin m 1 + fourSfsRawBin m 3) / fourSfsTotal m := by
  change (∑ k : Fin 3, (fourSfsUnfoldedLaw m).mass k *
      (if (0 : Fin 2) = foldFour k then 1 else 0)) = _
  rw [Fin.sum_univ_three]
  simp only [fourSfsUnfoldedLaw, foldFour, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

lemma fourSfsFoldedLaw_mass_one (m : FourSfsModel) :
    (fourSfsFoldedLaw m).mass 1 = fourSfsRawBin m 2 / fourSfsTotal m := by
  change (∑ k : Fin 3, (fourSfsUnfoldedLaw m).mass k *
      (if (1 : Fin 2) = foldFour k then 1 else 0)) = _
  rw [Fin.sum_univ_three]
  simp only [fourSfsUnfoldedLaw, foldFour, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num

theorem realSplit1_fourSfs_folded_to_unfolded :
    MeasureRefines realFourSfsUnfoldedChannel realFourSfsFoldedChannel ∧
    ∃ c : ℝ, (743381 / 100000 : ℝ) < c ∧ c < 371691 / 50000 ∧
      ∀ s, c ≤ s →
        ∃ mNeut : FourSfsModel,
          MeasureObsEquiv realFourSfsFoldedChannel mNeut (.genicPrf s) ∧
          realFourSfsUnfoldedChannel.law mNeut ≠ realFourSfsUnfoldedChannel.law (.genicPrf s) ∧
          0 < tvMeasure (realFourSfsUnfoldedChannel.law mNeut)
            (realFourSfsUnfoldedChannel.law (.genicPrf s)) ∧
          MeasureStrictRefines realFourSfsUnfoldedChannel realFourSfsFoldedChannel ∧
          MeasureSplitsFiber realFourSfsUnfoldedChannel
            (MeasureFiber realFourSfsFoldedChannel mNeut) := by
  refine ⟨realFourSfsUnfolded_refines_folded, ?_⟩
  obtain ⟨c, hc1, hc2, hcross⟩ := genicPrf_four_folded_matches_beyond_unfolded_crossing
  refine ⟨c, hc1, hc2, fun s hs => ?_⟩
  have hnomatch :
      ¬ FourSampleEpochSfsMatch (genicPrfBin s 4 1) (genicPrfBin s 4 2) (genicPrfBin s 4 3) :=
    (hcross s hs).2
  have hbounds := genicPrf_four_folded_bin_bounds s
  obtain ⟨cE, aE, hE, h13, h2⟩ := exists_positive_two_epoch_four_folded_sfs hbounds.1 hbounds.2
  let mNeut : FourSfsModel := .neutralEpoch 1 cE aE hE
  have htot_eq : fourSfsTotal mNeut = fourSfsTotal (.genicPrf s) := by
    unfold fourSfsTotal fourSfsRawBin
    dsimp only [mNeut]
    linarith
  have hfold_law : fourSfsFoldedLaw mNeut = fourSfsFoldedLaw (.genicPrf s) := by
    apply law_ext
    intro b
    fin_cases b
    · change (fourSfsFoldedLaw mNeut).mass 0 = (fourSfsFoldedLaw (.genicPrf s)).mass 0
      rw [fourSfsFoldedLaw_mass_zero, fourSfsFoldedLaw_mass_zero, htot_eq]
      dsimp only [mNeut, fourSfsRawBin]
      rw [h13]
    · change (fourSfsFoldedLaw mNeut).mass 1 = (fourSfsFoldedLaw (.genicPrf s)).mass 1
      rw [fourSfsFoldedLaw_mass_one, fourSfsFoldedLaw_mass_one, htot_eq]
      dsimp only [mNeut, fourSfsRawBin]
      rw [h2]
  have hfold_eq : MeasureObsEquiv realFourSfsFoldedChannel mNeut (.genicPrf s) :=
    (obsEquiv_iff_measureObsEquiv realFourSfsFoldedObs mNeut (.genicPrf s)).mp hfold_law
  have hunfold_ne :
      realFourSfsUnfoldedChannel.law mNeut ≠ realFourSfsUnfoldedChannel.law (.genicPrf s) := by
    intro heq
    have hlaw : fourSfsUnfoldedLaw mNeut = fourSfsUnfoldedLaw (.genicPrf s) :=
      lawToMeasure_injective heq
    have htot_ne : fourSfsTotal (.genicPrf s) ≠ 0 := ne_of_gt (fourSfsTotal_pos (.genicPrf s))
    have hbin : ∀ k : Fin 3,
        fourSfsRawBin mNeut (k.1 + 1) = fourSfsRawBin (.genicPrf s) (k.1 + 1) := by
      intro k
      have hk := congrArg (fun L : Law (Fin 3) => L.mass k) hlaw
      change fourSfsRawBin mNeut (k.1 + 1) / fourSfsTotal mNeut =
        fourSfsRawBin (.genicPrf s) (k.1 + 1) / fourSfsTotal (.genicPrf s) at hk
      rw [htot_eq] at hk
      exact (div_left_inj' htot_ne).mp hk
    exact hnomatch ⟨1, cE, aE, hE, hbin 0, hbin 1, hbin 2⟩
  have htv : 0 < tvMeasure (realFourSfsUnfoldedChannel.law mNeut)
      (realFourSfsUnfoldedChannel.law (.genicPrf s)) :=
    tvMeasure_pos_of_ne hunfold_ne
  have hsplit : MeasureSplitsFiber realFourSfsUnfoldedChannel
      (MeasureFiber realFourSfsFoldedChannel mNeut) :=
    ⟨mNeut, rfl, .genicPrf s, hfold_eq.symm, hunfold_ne⟩
  have hstrict : MeasureStrictRefines realFourSfsUnfoldedChannel realFourSfsFoldedChannel :=
    measure_strictRefinement_of_splits_base_fiber realFourSfsUnfolded_refines_folded
      (fun _ hm1 _ hm2 => hm1.trans hm2.symm) hsplit
  exact ⟨mNeut, hfold_eq, hunfold_ne, htv, hstrict, hsplit⟩

def realDurationChannel : MeasureObsChannel Bool (ℝ × ℝ) where
  law := fun b => if b then FoldedCounts.comparator.durationLaw else FoldedCounts.source.durationLaw
  isProb := fun b => by
    cases b
    · change IsProbabilityMeasure FoldedCounts.source.durationLaw
      rw [FoldedCounts.source, FoldedCounts.scalar_duration_law]
      have : IsProbabilityMeasure (FoldedCounts.exponential (3 / 2)) :=
        FoldedCounts.exponential_probability (by norm_num)
      have : IsProbabilityMeasure (FoldedCounts.exponential 2) :=
        FoldedCounts.exponential_probability (by norm_num)
      infer_instance
    · change IsProbabilityMeasure FoldedCounts.comparator.durationLaw
      rw [FoldedCounts.comparator, FoldedCounts.scalar_duration_law]
      have : IsProbabilityMeasure (FoldedCounts.exponential 3) :=
        FoldedCounts.exponential_probability (by norm_num)
      have : IsProbabilityMeasure (FoldedCounts.exponential 1) :=
        FoldedCounts.exponential_probability (by norm_num)
      infer_instance

def realTotalLengthChannel : MeasureObsChannel Bool ℝ where
  law := fun b => (realDurationChannel.law b).map FoldedCounts.totalLength
  isProb := fun b =>
    ⟨by
      rw [Measure.map_apply FoldedCounts.measurable_totalLength MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩

lemma exponential_apply_Ioi {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    FoldedCounts.exponential a (Set.Ioi t) = ENNReal.ofReal (Real.exp (-a * t)) := by
  unfold FoldedCounts.exponential
  rw [withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi ht)]
  have hshift := ExponentialTwoEvent.shifted_lintegral ha t
  have hrew : ∀ s : ℝ, ENNReal.ofReal (a * Real.exp (-a * s)) =
      ENNReal.ofReal (Real.exp (-a * t)) *
        ENNReal.ofReal (ExponentialTwoEvent.shiftedDensity a t s) := by
    intro s
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    unfold ExponentialTwoEvent.shiftedDensity
    rw [show a * Real.exp (-a * s) = Real.exp (-a * t) * (a * Real.exp (-a * (s - t))) by
      rw [← mul_left_comm, ← Real.exp_add]; congr 2; ring]
  simp_rw [hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [hshift, mul_one]

lemma exponential_real_Ioi {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    (FoldedCounts.exponential a).real (Set.Ioi t) = Real.exp (-a * t) := by
  rw [Measure.real, exponential_apply_Ioi ha ht, ENNReal.toReal_ofReal (Real.exp_pos _).le]

private lemma exponential_apply_Ioi_one {a : ℝ} (ha : 0 < a) :
    FoldedCounts.exponential a (Set.Ioi (1 : ℝ)) = ENNReal.ofReal (Real.exp (-a)) := by
  simpa only [mul_one] using exponential_apply_Ioi ha zero_le_one

theorem realSplit1b_duration_vs_totalLength :
    MeasureRefines realDurationChannel realTotalLengthChannel ∧
    MeasureObsEquiv realTotalLengthChannel false true ∧
    realDurationChannel.law false ≠ realDurationChannel.law true ∧
    0 < tvMeasure (realDurationChannel.law false) (realDurationChannel.law true) ∧
    MeasureStrictRefines realDurationChannel realTotalLengthChannel ∧
    MeasureSplitsFiber realDurationChannel (MeasureFiber realTotalLengthChannel false) := by
  have href : MeasureRefines realDurationChannel realTotalLengthChannel :=
    measureRefines_of_measurable_map FoldedCounts.measurable_totalLength (fun _ => rfl)
  have heq_tot : MeasureObsEquiv realTotalLengthChannel false true := by
    change FoldedCounts.source.durationLaw.map FoldedCounts.totalLength =
      FoldedCounts.comparator.durationLaw.map FoldedCounts.totalLength
    exact FoldedCounts.source_totalLength_law
  have hne : realDurationChannel.law false ≠ realDurationChannel.law true := by
    intro h
    have happ := congrArg (fun μ : Measure (ℝ × ℝ) => μ (Set.Ioi (1 : ℝ) ×ˢ Set.univ)) h
    change FoldedCounts.source.durationLaw (Set.Ioi (1 : ℝ) ×ˢ Set.univ) =
      FoldedCounts.comparator.durationLaw (Set.Ioi (1 : ℝ) ×ˢ Set.univ) at happ
    rw [FoldedCounts.source, FoldedCounts.comparator,
      FoldedCounts.scalar_duration_law, FoldedCounts.scalar_duration_law] at happ
    have : IsProbabilityMeasure (FoldedCounts.exponential 2) :=
      FoldedCounts.exponential_probability (by norm_num)
    have : IsProbabilityMeasure (FoldedCounts.exponential 1) :=
      FoldedCounts.exponential_probability (by norm_num)
    rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, mul_one,
      exponential_apply_Ioi_one (by norm_num), exponential_apply_Ioi_one (by norm_num)] at happ
    have hreal : Real.exp (-(3 / 2 : ℝ)) = Real.exp (-3) :=
      (ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le).mp happ
    have hlt : Real.exp (-3) < Real.exp (-(3 / 2 : ℝ)) := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have htv : 0 < tvMeasure (realDurationChannel.law false) (realDurationChannel.law true) :=
    tvMeasure_pos_of_ne hne
  have hsplit : MeasureSplitsFiber realDurationChannel
      (MeasureFiber realTotalLengthChannel false) :=
    ⟨false, rfl, true, heq_tot.symm, hne⟩
  have hstrict : MeasureStrictRefines realDurationChannel realTotalLengthChannel :=
    measure_strictRefinement_of_splits_base_fiber href
      (fun _ hm1 _ hm2 => hm1.trans hm2.symm) hsplit
  exact ⟨href, heq_tot, hne, htv, hstrict, hsplit⟩

abbrev PairParam := { ℓ : ℝ // 0 ≤ ℓ ∧ ℓ ≤ 1 }

def pairAgreeMap {H : Type*} [DecidableEq H] (xy : H × H) : Bool :=
  decide (xy.1 = xy.2)

def realPairReportObs {K : ℕ} {H : Type*} [Fintype H]
    (E : PairObservationChannel.Channel K H) : ObsChannel PairParam (H × H) where
  law := fun p => reportedLaw E p.1 p.2

def realPairAgreementObs {K : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (E : PairObservationChannel.Channel K H) : ObsChannel PairParam Bool where
  law := fun p => detPushforward (reportedLaw E p.1 p.2) pairAgreeMap

def realPairReportChannel {K : ℕ} {H : Type*} [Fintype H]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    (E : PairObservationChannel.Channel K H) : MeasureObsChannel PairParam (H × H) :=
  (realPairReportObs E).toMeasureChannel

def realPairAgreementChannel {K : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (E : PairObservationChannel.Channel K H) : MeasureObsChannel PairParam Bool :=
  (realPairAgreementObs E).toMeasureChannel

lemma realPairAgreementObs_mass_true {K : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (E : PairObservationChannel.Channel K H) (p : PairParam) :
    ((realPairAgreementObs E).law p).mass true = agreement E p.1 := by
  change (∑ xy : H × H,
      reportedMass E p.1 xy.1 xy.2 * (if true = decide (xy.1 = xy.2) then 1 else 0)) =
    ∑ x : H, reportedMass E p.1 x x
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  have hinner : ∀ y : H,
      reportedMass E p.1 x y * (if true = decide (x = y) then 1 else 0) =
      if y = x then reportedMass E p.1 x y else 0 := by
    intro y
    by_cases h : x = y
    · subst h; simp
    · have hne : y ≠ x := Ne.symm h
      simp [h, hne]
  simp_rw [hinner]
  simp

theorem realSplit2_unstratified_to_noisy_strata {K : ℕ} {H : Type*}
    [Fintype H] [DecidableEq H] [MeasurableSpace H] [MeasurableSingletonClass H]
    (E₀ E : PairObservationChannel.Channel K H)
    (hE₀ : retainedVariance E₀ = 0) (hE : Informative E)
    (p₁ p₂ : PairParam) (hne : p₁.1 ≠ p₂.1) :
    MeasureRefines (realPairReportChannel E) (realPairAgreementChannel E) ∧
    MeasureRefines (realPairReportChannel E) (realPairReportChannel E₀) ∧
    MeasureRefines (realPairAgreementChannel E) (realPairReportChannel E₀) ∧
    (∀ q₁ q₂ : PairParam, MeasureObsEquiv (realPairReportChannel E₀) q₁ q₂) ∧
    (realPairAgreementChannel E).law p₁ ≠ (realPairAgreementChannel E).law p₂ ∧
    (realPairReportChannel E).law p₁ ≠ (realPairReportChannel E).law p₂ ∧
    0 < tvMeasure ((realPairAgreementChannel E).law p₁) ((realPairAgreementChannel E).law p₂) ∧
    0 < tvMeasure ((realPairReportChannel E).law p₁) ((realPairReportChannel E).law p₂) ∧
    MeasureStrictRefines (realPairAgreementChannel E) (realPairReportChannel E₀) ∧
    MeasureStrictRefines (realPairReportChannel E) (realPairReportChannel E₀) ∧
    MeasureSplitsFiber (realPairAgreementChannel E)
      (MeasureFiber (realPairReportChannel E₀) p₁) ∧
    MeasureSplitsFiber (realPairReportChannel E)
      (MeasureFiber (realPairReportChannel E₀) p₁) := by
  have href_ra : MeasureRefines (realPairReportChannel E) (realPairAgreementChannel E) :=
    measureRefines_of_detPushforward (realPairReportObs E) (realPairAgreementObs E)
      pairAgreeMap (fun _ => rfl)
  have hconst_E₀ : ∀ q : PairParam,
      (realPairReportChannel E₀).law q = (realPairReportChannel E₀).law p₁ := by
    intro q
    apply congrArg lawToMeasure
    apply law_ext
    intro xy
    change reportedMass E₀ q.1 xy.1 xy.2 = reportedMass E₀ p₁.1 xy.1 xy.2
    rw [erased_mass E₀ hE₀ q.1, erased_mass E₀ hE₀ p₁.1]
  have heq_E₀ : ∀ q₁ q₂ : PairParam, MeasureObsEquiv (realPairReportChannel E₀) q₁ q₂ :=
    fun q₁ q₂ => (hconst_E₀ q₁).trans (hconst_E₀ q₂).symm
  have href_r0 : MeasureRefines (realPairReportChannel E) (realPairReportChannel E₀) :=
    measureRefines_of_const_law _ _ ((realPairReportChannel E₀).law p₁) hconst_E₀
  have href_a0 : MeasureRefines (realPairAgreementChannel E) (realPairReportChannel E₀) :=
    measureRefines_of_const_law _ _ ((realPairReportChannel E₀).law p₁) hconst_E₀
  have hne_ag : (realPairAgreementChannel E).law p₁ ≠ (realPairAgreementChannel E).law p₂ := by
    intro h
    have hlaw : (realPairAgreementObs E).law p₁ = (realPairAgreementObs E).law p₂ :=
      lawToMeasure_injective h
    have htrue := congrArg (fun L : Law Bool => L.mass true) hlaw
    rw [realPairAgreementObs_mass_true, realPairAgreementObs_mass_true] at htrue
    exact hne (informative_agreement_injective E hE htrue)
  have hne_rep : (realPairReportChannel E).law p₁ ≠ (realPairReportChannel E).law p₂ :=
    fun h => hne_ag (measureRefines_obsEquiv href_ra h)
  have htv_ag := tvMeasure_pos_of_ne hne_ag
  have htv_rep := tvMeasure_pos_of_ne hne_rep
  have hsplit_ag : MeasureSplitsFiber (realPairAgreementChannel E)
      (MeasureFiber (realPairReportChannel E₀) p₁) :=
    ⟨p₁, rfl, p₂, hconst_E₀ p₂, hne_ag⟩
  have hsplit_rep : MeasureSplitsFiber (realPairReportChannel E)
      (MeasureFiber (realPairReportChannel E₀) p₁) :=
    ⟨p₁, rfl, p₂, hconst_E₀ p₂, hne_rep⟩
  have hstrict_ag : MeasureStrictRefines (realPairAgreementChannel E) (realPairReportChannel E₀) :=
    measure_strictRefinement_of_splits_base_fiber href_a0
      (fun _ hm1 _ hm2 => hm1.trans hm2.symm) hsplit_ag
  have hstrict_rep : MeasureStrictRefines (realPairReportChannel E) (realPairReportChannel E₀) :=
    measure_strictRefinement_of_splits_base_fiber href_r0
      (fun _ hm1 _ hm2 => hm1.trans hm2.symm) hsplit_rep
  exact ⟨href_ra, href_r0, href_a0, heq_E₀, hne_ag, hne_rep, htv_ag, htv_rep,
    hstrict_ag, hstrict_rep, hsplit_ag, hsplit_rep⟩

def castFinLaw {a b : ℕ} (h : a = b) (μ : Law (Fin (a + 1))) : Law (Fin (b + 1)) where
  mass := fun i => μ.mass (i.cast (by rw [h]))
  nonneg := fun i => μ.nonneg _
  total := by
    subst h
    exact μ.total

lemma wfSingleTimeSampleLaw_castFinLaw {a b : ℕ} (h : a = b)
    (μ : Law (Fin (a + 1))) (n1 : ℕ) :
    wfSingleTimeSampleLaw b (castFinLaw h μ) n1 = wfSingleTimeSampleLaw a μ n1 := by
  subst h
  apply law_ext
  intro i
  rfl

structure WFModelParam (K N0 : ℕ) where
  N : Fin (K + 1) → ℕ
  hN : ∀ t, 0 < N t
  hN0 : N 0 = N0
  s : ℝ
  μ0 : Law (Fin (N0 + 1))

def realWFTwoTimeObs (K N0 n1 n2 : ℕ) :
    ObsChannel (WFModelParam K N0) (Fin (n1 + 1) × Fin (n2 + 1)) where
  law := fun m => wfTwoTimeSampleLaw m.N m.s (castFinLaw m.hN0.symm m.μ0) n1 n2

def realWFSingleTimeObs (K N0 n1 : ℕ) :
    ObsChannel (WFModelParam K N0) (Fin (n1 + 1)) where
  law := fun m => wfSingleTimeSampleLaw N0 m.μ0 n1

def realWFTwoTimeChannel (K N0 n1 n2 : ℕ) :
    MeasureObsChannel (WFModelParam K N0) (Fin (n1 + 1) × Fin (n2 + 1)) :=
  (realWFTwoTimeObs K N0 n1 n2).toMeasureChannel

def realWFSingleTimeChannel (K N0 n1 : ℕ) :
    MeasureObsChannel (WFModelParam K N0) (Fin (n1 + 1)) :=
  (realWFSingleTimeObs K N0 n1).toMeasureChannel

theorem realWFTwoTime_refines_singleTime (K N0 n1 n2 : ℕ) :
    MeasureRefines (realWFTwoTimeChannel K N0 n1 n2) (realWFSingleTimeChannel K N0 n1) :=
  measureRefines_of_detPushforward (realWFTwoTimeObs K N0 n1 n2) (realWFSingleTimeObs K N0 n1)
    Prod.fst fun m => by
      change detPushforward (wfTwoTimeSampleLaw m.N m.s (castFinLaw m.hN0.symm m.μ0) n1 n2)
        Prod.fst = wfSingleTimeSampleLaw N0 m.μ0 n1
      rw [wfTwoTimeSampleLaw_fst_marginal, wfSingleTimeSampleLaw_castFinLaw]

theorem realSplit3_wf_singleTime_to_twoTime {K N0 n1 n2 : ℕ}
    (hK : 1 ≤ K) (hn1 : 2 ≤ n1) (hn2 : 1 ≤ n2)
    (mNeut mSel : WFModelParam K N0)
    (hμ : mNeut.μ0 = mSel.μ0) (hneut : mNeut.s = 0) (hsel : 0 < mSel.s)
    (hsupp : ∃ k0 : Fin (N0 + 1), 0 < mSel.μ0.mass k0 ∧ 0 < (k0 : ℕ) ∧ (k0 : ℕ) < N0) :
    MeasureRefines (realWFTwoTimeChannel K N0 n1 n2) (realWFSingleTimeChannel K N0 n1) ∧
    MeasureObsEquiv (realWFSingleTimeChannel K N0 n1) mNeut mSel ∧
    (realWFTwoTimeChannel K N0 n1 n2).law mNeut ≠
      (realWFTwoTimeChannel K N0 n1 n2).law mSel ∧
    0 < tvMeasure ((realWFTwoTimeChannel K N0 n1 n2).law mNeut)
      ((realWFTwoTimeChannel K N0 n1 n2).law mSel) ∧
    MeasureStrictRefines (realWFTwoTimeChannel K N0 n1 n2)
      (realWFSingleTimeChannel K N0 n1) ∧
    MeasureSplitsFiber (realWFTwoTimeChannel K N0 n1 n2)
      (MeasureFiber (realWFSingleTimeChannel K N0 n1) mNeut) := by
  have href := realWFTwoTime_refines_singleTime K N0 n1 n2
  have hsingle_eq : MeasureObsEquiv (realWFSingleTimeChannel K N0 n1) mNeut mSel := by
    change lawToMeasure (wfSingleTimeSampleLaw N0 mNeut.μ0 n1) =
      lawToMeasure (wfSingleTimeSampleLaw N0 mSel.μ0 n1)
    rw [hμ]
  have htwo_ne : (realWFTwoTimeChannel K N0 n1 n2).law mNeut ≠
      (realWFTwoTimeChannel K N0 n1 n2).law mSel := by
    intro heq
    have hlaw : (realWFTwoTimeObs K N0 n1 n2).law mNeut =
        (realWFTwoTimeObs K N0 n1 n2).law mSel :=
      lawToMeasure_injective heq
    have hpt : ∀ (a : Fin (n1 + 1)) (b : Fin (n2 + 1)),
        wfTwoTimeSpectrum mNeut.N mNeut.s (castFinLaw mNeut.hN0.symm mNeut.μ0) n1 n2 a b =
        wfTwoTimeSpectrum mSel.N mSel.s (castFinLaw mSel.hN0.symm mSel.μ0) n1 n2 a b :=
      fun a b => congrArg (fun L : Law (Fin (n1 + 1) × Fin (n2 + 1)) => L.mass (a, b)) hlaw
    have htest_eq :
        twoTimeTest n1 n2
          (wfTwoTimeSpectrum mNeut.N mNeut.s (castFinLaw mNeut.hN0.symm mNeut.μ0) n1 n2) 2 =
        twoTimeTest n1 n2
          (wfTwoTimeSpectrum mSel.N mSel.s (castFinLaw mSel.hN0.symm mSel.μ0) n1 n2) 2 := by
      unfold twoTimeTest
      have hsum1 :
          (∑ j : Fin (n2 + 1), (1 - (j : ℝ) / (n2 : ℝ)) *
            wfTwoTimeSpectrum mNeut.N mNeut.s
              (castFinLaw mNeut.hN0.symm mNeut.μ0) n1 n2 2 j) =
          ∑ j : Fin (n2 + 1), (1 - (j : ℝ) / (n2 : ℝ)) *
            wfTwoTimeSpectrum mSel.N mSel.s
              (castFinLaw mSel.hN0.symm mSel.μ0) n1 n2 2 j := by
        refine sum_congr rfl fun j _ => ?_
        have h := hpt ⟨2, by omega⟩ j
        simpa using congrArg (fun t => (1 - (j : ℝ) / (n2 : ℝ)) * t) h
      have hsum2 :
          (∑ j : Fin (n2 + 1), ((j : ℝ) / (n2 : ℝ)) *
            wfTwoTimeSpectrum mNeut.N mNeut.s
              (castFinLaw mNeut.hN0.symm mNeut.μ0) n1 n2 (2 - 1) j) =
          ∑ j : Fin (n2 + 1), ((j : ℝ) / (n2 : ℝ)) *
            wfTwoTimeSpectrum mSel.N mSel.s
              (castFinLaw mSel.hN0.symm mSel.μ0) n1 n2 (2 - 1) j := by
        refine sum_congr rfl fun j _ => ?_
        have h := hpt ⟨1, by omega⟩ j
        simpa using congrArg (fun t => ((j : ℝ) / (n2 : ℝ)) * t) h
      rw [hsum1, hsum2]
    have hzero :
        twoTimeTest n1 n2
          (wfTwoTimeSpectrum mNeut.N mNeut.s (castFinLaw mNeut.hN0.symm mNeut.μ0) n1 n2) 2 = 0 := by
      rw [hneut]
      exact wf_twoTimeTest_zero_neutral mNeut.N mNeut.hN _ le_rfl hn1 hn2
    have hsupp_cast : ∃ k0 : Fin (mSel.N 0 + 1),
        0 < (castFinLaw mSel.hN0.symm mSel.μ0).mass k0 ∧
        0 < (k0 : ℕ) ∧ (k0 : ℕ) < mSel.N 0 := by
      rcases hsupp with ⟨k0, hmass, hk0, hkN⟩
      refine ⟨k0.cast (by rw [mSel.hN0]), ?_, ?_, ?_⟩
      · simpa [castFinLaw] using hmass
      · simpa using hk0
      · simpa [mSel.hN0] using hkN
    have hneg :
        twoTimeTest n1 n2
          (wfTwoTimeSpectrum mSel.N mSel.s (castFinLaw mSel.hN0.symm mSel.μ0) n1 n2) 2 < 0 :=
      wf_twoTimeTest_neg_selected mSel.N mSel.hN hK hsel _ hsupp_cast le_rfl hn1 hn2
    linarith
  have htv := tvMeasure_pos_of_ne htwo_ne
  have hsplit : MeasureSplitsFiber (realWFTwoTimeChannel K N0 n1 n2)
      (MeasureFiber (realWFSingleTimeChannel K N0 n1) mNeut) :=
    ⟨mNeut, rfl, mSel, hsingle_eq.symm, htwo_ne⟩
  have hstrict : MeasureStrictRefines (realWFTwoTimeChannel K N0 n1 n2)
      (realWFSingleTimeChannel K N0 n1) :=
    measure_strictRefinement_of_splits_base_fiber href
      (fun _ hm1 _ hm2 => hm1.trans hm2.symm) hsplit
  exact ⟨href, hsingle_eq, htwo_ne, htv, hstrict, hsplit⟩

structure KilledPairKernel where
  A : Kernel2
  nonneg : ∀ i j, 0 ≤ A i j
  row_le_one : ∀ i, A i 0 + A i 1 ≤ 1

lemma killedPairKernel_s1_bounds (k : KilledPairKernel) (i : Fin 2) :
    0 ≤ survival k.A 1 i ∧ survival k.A 1 i ≤ 1 := by
  rw [survival_one]
  exact ⟨add_nonneg (k.nonneg i 0) (k.nonneg i 1), k.row_le_one i⟩

lemma killedPairKernel_s2_bounds (k : KilledPairKernel) (i : Fin 2) :
    0 ≤ survival k.A 2 i ∧ survival k.A 2 i ≤ survival k.A 1 i := by
  rw [survival_two]
  have h0 := killedPairKernel_s1_bounds k 0
  have h1 := killedPairKernel_s1_bounds k 1
  have ha0 := k.nonneg i 0
  have ha1 := k.nonneg i 1
  have hs1 := survival_one k.A i
  constructor
  · exact add_nonneg (mul_nonneg ha0 h0.1) (mul_nonneg ha1 h1.1)
  · nlinarith

def pairOneDateLaw (k : KilledPairKernel) : Law (Fin 2 × Bool) where
  mass := fun p =>
    if p.2 then (1 / 2) * survival k.A 1 p.1 else (1 / 2) * (1 - survival k.A 1 p.1)
  nonneg := fun p => by
    have hs := killedPairKernel_s1_bounds k p.1
    cases p.2 <;> dsimp <;> linarith
  total := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ i : Fin 2,
        (∑ b : Bool,
          if b then (1 / 2) * survival k.A 1 i else (1 / 2) * (1 - survival k.A 1 i)) = 1 / 2 := by
      intro i; simp; ring
    simp_rw [hrow, Fin.sum_univ_two]
    norm_num

def pairTwoDateLaw (k : KilledPairKernel) : Law (Fin 2 × Fin 3) where
  mass := fun p =>
    match p.2 with
    | ⟨0, _⟩ => (1 / 2) * (1 - survival k.A 1 p.1)
    | ⟨1, _⟩ => (1 / 2) * (survival k.A 1 p.1 - survival k.A 2 p.1)
    | ⟨2, _⟩ => (1 / 2) * survival k.A 2 p.1
  nonneg := fun p => by
    have hs1 := killedPairKernel_s1_bounds k p.1
    have hs2 := killedPairKernel_s2_bounds k p.1
    rcases p with ⟨i, j⟩
    fin_cases j <;> dsimp <;> linarith
  total := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ i : Fin 2,
        (∑ j : Fin 3,
          match j with
          | ⟨0, _⟩ => (1 / 2) * (1 - survival k.A 1 i)
          | ⟨1, _⟩ => (1 / 2) * (survival k.A 1 i - survival k.A 2 i)
          | ⟨2, _⟩ => (1 / 2) * survival k.A 2 i) = 1 / 2 := by
      intro i; rw [Fin.sum_univ_three]; dsimp; ring
    simp_rw [hrow, Fin.sum_univ_two]
    norm_num

def pairNextStateLaw (k : KilledPairKernel) : Law (Fin 2 × Option (Fin 2)) where
  mass := fun p =>
    match p.2 with
    | none => (1 / 2) * (1 - survival k.A 1 p.1)
    | some j => (1 / 2) * k.A p.1 j
  nonneg := fun p => by
    rcases p with ⟨i, o⟩
    cases o with
    | none =>
      have hs1 := killedPairKernel_s1_bounds k i
      dsimp; linarith
    | some j =>
      have ha := k.nonneg i j
      dsimp; linarith
  total := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ i : Fin 2,
        (∑ o : Option (Fin 2),
          match o with
          | none => (1 / 2) * (1 - survival k.A 1 i)
          | some j => (1 / 2) * k.A i j) = 1 / 2 := by
      intro i
      rw [Fintype.sum_option, Fin.sum_univ_two, survival_one]
      ring
    simp_rw [hrow, Fin.sum_univ_two]
    norm_num

def realPairOneDateObs : ObsChannel KilledPairKernel (Fin 2 × Bool) where
  law := pairOneDateLaw

def realPairTwoDateObs : ObsChannel KilledPairKernel (Fin 2 × Fin 3) where
  law := pairTwoDateLaw

def realPairNextStateObs : ObsChannel KilledPairKernel (Fin 2 × Option (Fin 2)) where
  law := pairNextStateLaw

def realPairOneDateChannel : MeasureObsChannel KilledPairKernel (Fin 2 × Bool) :=
  realPairOneDateObs.toMeasureChannel

def realPairTwoDateChannel : MeasureObsChannel KilledPairKernel (Fin 2 × Fin 3) :=
  realPairTwoDateObs.toMeasureChannel

scoped instance instMeasurableSpaceOptionFin2 : MeasurableSpace (Option (Fin 2)) := ⊤

scoped instance instDiscreteMeasurableSpaceOptionFin2 :
    DiscreteMeasurableSpace (Option (Fin 2)) := ⟨fun _ => trivial⟩

def realPairNextStateChannel : MeasureObsChannel KilledPairKernel (Fin 2 × Option (Fin 2)) :=
  realPairNextStateObs.toMeasureChannel

def twoDateToOneDate (p : Fin 2 × Fin 3) : Fin 2 × Bool :=
  (p.1, decide (p.2 ≠ 0))

def nextStateToOneDate (p : Fin 2 × Option (Fin 2)) : Fin 2 × Bool :=
  (p.1, p.2.isSome)

theorem realPairTwoDate_refines_oneDate :
    MeasureRefines realPairTwoDateChannel realPairOneDateChannel :=
  measureRefines_of_detPushforward realPairTwoDateObs realPairOneDateObs twoDateToOneDate
    fun k => by
      apply law_ext
      rintro ⟨i, b⟩
      change (∑ p : Fin 2 × Fin 3,
        (pairTwoDateLaw k).mass p * (if (i, b) = twoDateToOneDate p then 1 else 0)) =
        (pairOneDateLaw k).mass (i, b)
      rw [Fintype.sum_prod_type]
      fin_cases i <;> cases b <;>
        simp [Fin.sum_univ_two, Fin.sum_univ_three, pairTwoDateLaw, pairOneDateLaw,
          twoDateToOneDate] <;> ring

theorem realPairNextState_refines_oneDate :
    MeasureRefines realPairNextStateChannel realPairOneDateChannel :=
  measureRefines_of_detPushforward realPairNextStateObs realPairOneDateObs nextStateToOneDate
    fun k => by
      apply law_ext
      rintro ⟨i, b⟩
      change (∑ p : Fin 2 × Option (Fin 2),
        (pairNextStateLaw k).mass p * (if (i, b) = nextStateToOneDate p then 1 else 0)) =
        (pairOneDateLaw k).mass (i, b)
      rw [Fintype.sum_prod_type]
      fin_cases i <;> cases b <;>
        simp [Fin.sum_univ_two, Fintype.sum_option, pairNextStateLaw, pairOneDateLaw,
          nextStateToOneDate, survival_one] <;> ring

theorem realPairTwoDate_injective_of_inhomogeneous {k₁ k₂ : KilledPairKernel}
    (hinhom : survival k₁.A 1 0 ≠ survival k₁.A 1 1)
    (heq : realPairTwoDateChannel.law k₁ = realPairTwoDateChannel.law k₂) :
    k₁.A = k₂.A := by
  have hlaw : pairTwoDateLaw k₁ = pairTwoDateLaw k₂ := lawToMeasure_injective heq
  have hs1 : survival k₁.A 1 = survival k₂.A 1 := by
    funext i
    have h0 := congrArg (fun L : Law (Fin 2 × Fin 3) => L.mass (i, 0)) hlaw
    change (1 / 2) * (1 - survival k₁.A 1 i) = (1 / 2) * (1 - survival k₂.A 1 i) at h0
    linarith
  have hs2 : survival k₁.A 2 = survival k₂.A 2 := by
    funext i
    have h2 := congrArg (fun L : Law (Fin 2 × Fin 3) => L.mass (i, 2)) hlaw
    change (1 / 2) * survival k₁.A 2 i = (1 / 2) * survival k₂.A 2 i at h2
    linarith
  exact unique_kernel k₁.A k₂.A hinhom hs1 hs2

def kInhom1 : KilledPairKernel where
  A := ![![1 / 2, 0], ![0, 1 / 4]]
  nonneg := fun i j => by fin_cases i <;> fin_cases j <;> norm_num
  row_le_one := fun i => by fin_cases i <;> norm_num

def kInhom2 : KilledPairKernel where
  A := ![![0, 1 / 2], ![1 / 4, 0]]
  nonneg := fun i j => by fin_cases i <;> fin_cases j <;> norm_num
  row_le_one := fun i => by fin_cases i <;> norm_num

def kDiagHalf : KilledPairKernel where
  A := ![![1 / 2, 0], ![0, 1 / 2]]
  nonneg := fun i j => by fin_cases i <;> fin_cases j <;> norm_num
  row_le_one := fun i => by fin_cases i <;> norm_num

def kUnifHalf : KilledPairKernel where
  A := ![![1 / 4, 1 / 4], ![1 / 4, 1 / 4]]
  nonneg := fun i j => by fin_cases i <;> fin_cases j <;> norm_num
  row_le_one := fun i => by fin_cases i <;> norm_num

lemma kInhom_oneDate_equiv : MeasureObsEquiv realPairOneDateChannel kInhom1 kInhom2 := by
  have hs1 : survival kInhom1.A 1 = survival kInhom2.A 1 := by
    funext i
    rw [survival_one, survival_one]
    fin_cases i <;> norm_num [kInhom1, kInhom2]
  apply congrArg lawToMeasure
  apply law_ext
  rintro ⟨i, b⟩
  change (pairOneDateLaw kInhom1).mass (i, b) = (pairOneDateLaw kInhom2).mass (i, b)
  simp only [pairOneDateLaw, hs1]

lemma kInhom_twoDate_ne :
    realPairTwoDateChannel.law kInhom1 ≠ realPairTwoDateChannel.law kInhom2 := by
  intro h
  have hlaw : pairTwoDateLaw kInhom1 = pairTwoDateLaw kInhom2 := lawToMeasure_injective h
  have h2 := congrArg (fun L : Law (Fin 2 × Fin 3) => L.mass (0, 2)) hlaw
  change (1 / 2) * survival kInhom1.A 2 0 = (1 / 2) * survival kInhom2.A 2 0 at h2
  rw [survival_two, survival_two, survival_one, survival_one, survival_one, survival_one] at h2
  norm_num [kInhom1, kInhom2] at h2

lemma kHalf_twoDate_equiv : MeasureObsEquiv realPairTwoDateChannel kDiagHalf kUnifHalf := by
  have hs1 : survival kDiagHalf.A 1 = survival kUnifHalf.A 1 := by
    funext i
    rw [survival_one, survival_one]
    fin_cases i <;> norm_num [kDiagHalf, kUnifHalf]
  have hs2 : survival kDiagHalf.A 2 = survival kUnifHalf.A 2 := by
    funext i
    rw [survival_two, survival_two, survival_one, survival_one, survival_one, survival_one]
    fin_cases i <;> norm_num [kDiagHalf, kUnifHalf]
  apply congrArg lawToMeasure
  apply law_ext
  rintro ⟨i, j⟩
  change (pairTwoDateLaw kDiagHalf).mass (i, j) = (pairTwoDateLaw kUnifHalf).mass (i, j)
  simp only [pairTwoDateLaw, hs1, hs2]

lemma kHalf_oneDate_equiv : MeasureObsEquiv realPairOneDateChannel kDiagHalf kUnifHalf :=
  measureRefines_obsEquiv realPairTwoDate_refines_oneDate kHalf_twoDate_equiv

lemma kHalf_nextState_ne :
    realPairNextStateChannel.law kDiagHalf ≠ realPairNextStateChannel.law kUnifHalf := by
  intro h
  have hlaw : pairNextStateLaw kDiagHalf = pairNextStateLaw kUnifHalf := lawToMeasure_injective h
  have h00 := congrArg (fun L : Law (Fin 2 × Option (Fin 2)) => L.mass (0, some 0)) hlaw
  change (1 / 2) * kDiagHalf.A 0 0 = (1 / 2) * kUnifHalf.A 0 0 at h00
  norm_num [kDiagHalf, kUnifHalf] at h00

lemma kInhom_nextState_ne :
    realPairNextStateChannel.law kInhom1 ≠ realPairNextStateChannel.law kInhom2 := by
  intro h
  have hlaw : pairNextStateLaw kInhom1 = pairNextStateLaw kInhom2 := lawToMeasure_injective h
  have h00 := congrArg (fun L : Law (Fin 2 × Option (Fin 2)) => L.mass (0, some 0)) hlaw
  change (1 / 2) * kInhom1.A 0 0 = (1 / 2) * kInhom2.A 0 0 at h00
  norm_num [kInhom1, kInhom2] at h00

theorem realSplit4a_pair_survival_and_transition :
    MeasureRefines realPairTwoDateChannel realPairOneDateChannel ∧
    MeasureRefines realPairNextStateChannel realPairOneDateChannel ∧
    (∀ k₁ k₂ : KilledPairKernel,
      survival k₁.A 1 0 ≠ survival k₁.A 1 1 →
      realPairTwoDateChannel.law k₁ = realPairTwoDateChannel.law k₂ → k₁.A = k₂.A) ∧
    MeasureStrictRefines realPairTwoDateChannel realPairOneDateChannel ∧
    MeasureObsEquiv realPairTwoDateChannel kDiagHalf kUnifHalf ∧
    MeasureStrictRefines realPairNextStateChannel realPairOneDateChannel ∧
    MeasureSplitsFiber realPairNextStateChannel
      (MeasureFiber realPairTwoDateChannel kDiagHalf) ∧
    MeasureSplitsFiber realPairNextStateChannel
      (MeasureFiber realPairOneDateChannel kDiagHalf) ∧
    0 < tvMeasure (realPairTwoDateChannel.law kInhom1) (realPairTwoDateChannel.law kInhom2) ∧
    0 < tvMeasure (realPairNextStateChannel.law kDiagHalf)
      (realPairNextStateChannel.law kUnifHalf) := by
  have hsplit_inhom : MeasureSplitsFiber realPairTwoDateChannel
      (MeasureFiber realPairOneDateChannel kInhom1) :=
    ⟨kInhom1, rfl, kInhom2, kInhom_oneDate_equiv.symm, kInhom_twoDate_ne⟩
  have hstrict_two : MeasureStrictRefines realPairTwoDateChannel realPairOneDateChannel :=
    measure_strictRefinement_of_splits_base_fiber realPairTwoDate_refines_oneDate
      (fun _ hm1 _ hm2 => hm1.trans hm2.symm) hsplit_inhom
  have hsplit_half_two : MeasureSplitsFiber realPairNextStateChannel
      (MeasureFiber realPairTwoDateChannel kDiagHalf) :=
    ⟨kDiagHalf, rfl, kUnifHalf, kHalf_twoDate_equiv.symm, kHalf_nextState_ne⟩
  have hsplit_half_one : MeasureSplitsFiber realPairNextStateChannel
      (MeasureFiber realPairOneDateChannel kDiagHalf) :=
    ⟨kDiagHalf, rfl, kUnifHalf, kHalf_oneDate_equiv.symm, kHalf_nextState_ne⟩
  have hstrict_next : MeasureStrictRefines realPairNextStateChannel realPairOneDateChannel :=
    measure_strictRefinement_of_splits_base_fiber realPairNextState_refines_oneDate
      (fun _ hm1 _ hm2 => hm1.trans hm2.symm) hsplit_half_one
  exact ⟨realPairTwoDate_refines_oneDate, realPairNextState_refines_oneDate,
    fun _ _ h heq => realPairTwoDate_injective_of_inhomogeneous h heq,
    hstrict_two, kHalf_twoDate_equiv, hstrict_next, hsplit_half_two, hsplit_half_one,
    tvMeasure_pos_of_ne kInhom_twoDate_ne, tvMeasure_pos_of_ne kHalf_nextState_ne⟩

def twoExpMixture (w lam1 lam2 : ℝ) : Measure ℝ :=
  ENNReal.ofReal w • FoldedCounts.exponential lam1 +
  ENNReal.ofReal (1 - w) • FoldedCounts.exponential lam2

lemma twoExpMixture_isProb {w lam1 lam2 : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (h1 : 0 < lam1) (h2 : 0 < lam2) :
    IsProbabilityMeasure (twoExpMixture w lam1 lam2) := by
  have := FoldedCounts.exponential_probability h1
  have := FoldedCounts.exponential_probability h2
  refine ⟨?_⟩
  simp only [twoExpMixture, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ,
    mul_one]
  rw [← ENNReal.ofReal_add hw0 (sub_nonneg.mpr hw1)]
  norm_num

lemma twoExpMixture_real_Ioi {w lam1 lam2 t : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (ht : 0 ≤ t) :
    (twoExpMixture w lam1 lam2).real (Set.Ioi t) =
      w * Real.exp (-lam1 * t) + (1 - w) * Real.exp (-lam2 * t) := by
  have he1 : 0 ≤ w * Real.exp (-lam1 * t) := mul_nonneg hw0 (Real.exp_pos _).le
  have he2 : 0 ≤ (1 - w) * Real.exp (-lam2 * t) :=
    mul_nonneg (sub_nonneg.mpr hw1) (Real.exp_pos _).le
  rw [Measure.real, twoExpMixture, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, exponential_apply_Ioi h1 ht, exponential_apply_Ioi h2 ht,
    ← ENNReal.ofReal_mul hw0, ← ENNReal.ofReal_mul (sub_nonneg.mpr hw1),
    ← ENNReal.ofReal_add he1 he2, ENNReal.toReal_ofReal (add_nonneg he1 he2)]

theorem twoExpMixture_ne_exponential {w lam1 lam2 : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (h1 : 0 < lam1) (h2 : 0 < lam2) (hne : lam1 ≠ lam2) :
    ∀ a : ℝ, 0 < a → twoExpMixture w lam1 lam2 ≠ FoldedCounts.exponential a := by
  intro a ha heq
  have hI1 := congrArg (fun μ : Measure ℝ => μ.real (Set.Ioi (1 : ℝ))) heq
  have hI2 := congrArg (fun μ : Measure ℝ => μ.real (Set.Ioi (2 : ℝ))) heq
  rw [twoExpMixture_real_Ioi hw0.le hw1.le h1 h2 (by norm_num),
    exponential_real_Ioi ha (by norm_num)] at hI1 hI2
  set x1 := Real.exp (-lam1)
  set x2 := Real.exp (-lam2)
  have hx12 : x1 ≠ x2 := fun h => hne (by linarith [Real.exp_injective h])
  have hsq1 : Real.exp (-lam1 * 2) = x1 ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hsq2 : Real.exp (-lam2 * 2) = x2 ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hsqa : Real.exp (-a * 2) = (Real.exp (-a * 1)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hI1' : w * x1 + (1 - w) * x2 = Real.exp (-a * 1) := by simpa only [mul_one] using hI1
  have hvar : w * x1 ^ 2 + (1 - w) * x2 ^ 2 - (w * x1 + (1 - w) * x2) ^ 2 =
      w * (1 - w) * (x1 - x2) ^ 2 := by ring
  have hpos : 0 < w * (1 - w) * (x1 - x2) ^ 2 := by
    have h1w : 0 < 1 - w := sub_pos.mpr hw1
    have hdx : 0 < (x1 - x2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx12)
    positivity
  rw [hsq1, hsq2, hsqa, ← hI1'] at hI2
  linarith

def threeExpMixture (w1 w2 w3 lam1 lam2 lam3 : ℝ) : Measure ℝ :=
  ENNReal.ofReal w1 • FoldedCounts.exponential lam1 +
  ENNReal.ofReal w2 • FoldedCounts.exponential lam2 +
  ENNReal.ofReal w3 • FoldedCounts.exponential lam3

lemma threeExpMixture_isProb {w1 w2 w3 lam1 lam2 lam3 : ℝ}
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3) (hsum : w1 + w2 + w3 = 1)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) :
    IsProbabilityMeasure (threeExpMixture w1 w2 w3 lam1 lam2 lam3) := by
  have := FoldedCounts.exponential_probability h1
  have := FoldedCounts.exponential_probability h2
  have := FoldedCounts.exponential_probability h3
  refine ⟨?_⟩
  simp only [threeExpMixture, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ,
    mul_one]
  rw [← ENNReal.ofReal_add hw1 hw2, ← ENNReal.ofReal_add (add_nonneg hw1 hw2) hw3, hsum,
    ENNReal.ofReal_one]

lemma threeExpMixture_real_Ioi {w1 w2 w3 lam1 lam2 lam3 t : ℝ}
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (ht : 0 ≤ t) :
    (threeExpMixture w1 w2 w3 lam1 lam2 lam3).real (Set.Ioi t) =
      w1 * Real.exp (-lam1 * t) + w2 * Real.exp (-lam2 * t) +
      w3 * Real.exp (-lam3 * t) := by
  have he1 : 0 ≤ w1 * Real.exp (-lam1 * t) := mul_nonneg hw1 (Real.exp_pos _).le
  have he2 : 0 ≤ w2 * Real.exp (-lam2 * t) := mul_nonneg hw2 (Real.exp_pos _).le
  have he3 : 0 ≤ w3 * Real.exp (-lam3 * t) := mul_nonneg hw3 (Real.exp_pos _).le
  rw [Measure.real, threeExpMixture, Measure.add_apply, Measure.add_apply,
    Measure.smul_apply, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul,
    exponential_apply_Ioi h1 ht, exponential_apply_Ioi h2 ht, exponential_apply_Ioi h3 ht,
    ← ENNReal.ofReal_mul hw1, ← ENNReal.ofReal_mul hw2, ← ENNReal.ofReal_mul hw3,
    ← ENNReal.ofReal_add he1 he2, ← ENNReal.ofReal_add (add_nonneg he1 he2) he3,
    ENNReal.toReal_ofReal (add_nonneg (add_nonneg he1 he2) he3)]

theorem threeExpMixture_ne_exponential {w1 w2 w3 lam1 lam2 lam3 : ℝ}
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3) (hsum : w1 + w2 + w3 = 1)
    (h1 : 0 < lam1) (h12 : lam1 < lam2) (h23 : lam2 < lam3) :
    ∀ a : ℝ, 0 < a → threeExpMixture w1 w2 w3 lam1 lam2 lam3 ≠ FoldedCounts.exponential a := by
  intro a ha heq
  have h2 : 0 < lam2 := h1.trans h12
  have h3 : 0 < lam3 := h2.trans h23
  have hI1 := congrArg (fun μ : Measure ℝ => μ.real (Set.Ioi (1 : ℝ))) heq
  have hI2 := congrArg (fun μ : Measure ℝ => μ.real (Set.Ioi (2 : ℝ))) heq
  rw [threeExpMixture_real_Ioi hw1.le hw2.le hw3.le h1 h2 h3 (by norm_num),
    exponential_real_Ioi ha (by norm_num)] at hI1 hI2
  set x1 := Real.exp (-lam1)
  set x2 := Real.exp (-lam2)
  set x3 := Real.exp (-lam3)
  have hx12 : x1 ≠ x2 := fun h => h12.ne (by linarith [Real.exp_injective h])
  have hsq1 : Real.exp (-lam1 * 2) = x1 ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hsq2 : Real.exp (-lam2 * 2) = x2 ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hsq3 : Real.exp (-lam3 * 2) = x3 ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hsqa : Real.exp (-a * 2) = (Real.exp (-a * 1)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hI1' : w1 * x1 + w2 * x2 + w3 * x3 = Real.exp (-a * 1) := by
    simpa only [mul_one] using hI1
  have hvar : w1 * x1 ^ 2 + w2 * x2 ^ 2 + w3 * x3 ^ 2 - (w1 * x1 + w2 * x2 + w3 * x3) ^ 2 =
      w1 * w2 * (x1 - x2) ^ 2 + w1 * w3 * (x1 - x3) ^ 2 + w2 * w3 * (x2 - x3) ^ 2 := by
    have hw3' : w3 = 1 - w1 - w2 := by linarith
    rw [hw3']
    ring
  have hpos : 0 < w1 * w2 * (x1 - x2) ^ 2 + w1 * w3 * (x1 - x3) ^ 2 +
      w2 * w3 * (x2 - x3) ^ 2 := by
    have hdx12 : 0 < (x1 - x2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx12)
    have h12pos : 0 < w1 * w2 * (x1 - x2) ^ 2 := by positivity
    have h13nn : 0 ≤ w1 * w3 * (x1 - x3) ^ 2 := by positivity
    have h23nn : 0 ≤ w2 * w3 * (x2 - x3) ^ 2 := by positivity
    linarith
  rw [hsq1, hsq2, hsq3, hsqa, ← hI1'] at hI2
  linarith

def islandPairLam1 (M : ℝ) : ℝ := ((4 * M + 1) - Real.sqrt (16 * M ^ 2 + 1)) / 2

def islandPairLam2 (M : ℝ) : ℝ := ((4 * M + 1) + Real.sqrt (16 * M ^ 2 + 1)) / 2

lemma islandPairLam_props {M : ℝ} (hM : 0 < M) :
    0 < islandPairLam1 M ∧ islandPairLam1 M < 1 / 2 ∧ 1 < islandPairLam2 M ∧
    islandPairLam1 M + islandPairLam2 M = 4 * M + 1 ∧
    islandPairLam1 M * islandPairLam2 M = 2 * M := by
  have hd_pos : 0 ≤ 16 * M ^ 2 + 1 := by positivity
  have hsq : (Real.sqrt (16 * M ^ 2 + 1)) ^ 2 = 16 * M ^ 2 + 1 := Real.sq_sqrt hd_pos
  have hs_nn : 0 ≤ Real.sqrt (16 * M ^ 2 + 1) := Real.sqrt_nonneg _
  have hs_lt : Real.sqrt (16 * M ^ 2 + 1) < 4 * M + 1 := by
    nlinarith [hsq, hs_nn]
  have h4M_lt : 4 * M < Real.sqrt (16 * M ^ 2 + 1) := by
    nlinarith [hsq, hs_nn]
  have h1_lt : 1 < Real.sqrt (16 * M ^ 2 + 1) := by
    nlinarith [hsq, hs_nn]
  unfold islandPairLam1 islandPairLam2
  refine ⟨by linarith, by linarith, by linarith, by ring, ?_⟩
  nlinarith [hsq]

def islandOneDemePairWeight (M : ℝ) : ℝ :=
  (islandPairLam2 M - 1) / (islandPairLam2 M - islandPairLam1 M)

def islandStationaryPairWeight (M : ℝ) : ℝ :=
  (islandPairLam2 M - 1 / 2) / (islandPairLam2 M - islandPairLam1 M)

lemma islandOneDemePairWeight_bounds {M : ℝ} (hM : 0 < M) :
    0 < islandOneDemePairWeight M ∧ islandOneDemePairWeight M < 1 := by
  obtain ⟨h1pos, h1lt, h2gt, _, _⟩ := islandPairLam_props hM
  unfold islandOneDemePairWeight
  have hden : 0 < islandPairLam2 M - islandPairLam1 M := by linarith
  exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩

lemma islandStationaryPairWeight_bounds {M : ℝ} (hM : 0 < M) :
    0 < islandStationaryPairWeight M ∧ islandStationaryPairWeight M < 1 := by
  obtain ⟨h1pos, h1lt, h2gt, _, _⟩ := islandPairLam_props hM
  unfold islandStationaryPairWeight
  have hden : 0 < islandPairLam2 M - islandPairLam1 M := by linarith
  exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩

def islandOneDemePairTimeLaw (M : ℝ) : Measure ℝ :=
  twoExpMixture (islandOneDemePairWeight M) (islandPairLam1 M) (islandPairLam2 M)

def islandStationaryPairTimeLaw (M : ℝ) : Measure ℝ :=
  twoExpMixture (islandStationaryPairWeight M) (islandPairLam1 M) (islandPairLam2 M)

lemma islandOneDemePairTimeLaw_isProb {M : ℝ} (hM : 0 < M) :
    IsProbabilityMeasure (islandOneDemePairTimeLaw M) := by
  obtain ⟨h1pos, _, h2gt, _, _⟩ := islandPairLam_props hM
  obtain ⟨hw0, hw1⟩ := islandOneDemePairWeight_bounds hM
  exact twoExpMixture_isProb hw0.le hw1.le h1pos (by linarith)

lemma islandStationaryPairTimeLaw_isProb {M : ℝ} (hM : 0 < M) :
    IsProbabilityMeasure (islandStationaryPairTimeLaw M) := by
  obtain ⟨h1pos, _, h2gt, _, _⟩ := islandPairLam_props hM
  obtain ⟨hw0, hw1⟩ := islandStationaryPairWeight_bounds hM
  exact twoExpMixture_isProb hw0.le hw1.le h1pos (by linarith)

theorem islandOneDemePairTimeLaw_ne_exponential {M : ℝ} (hM : 0 < M) :
    ∀ a : ℝ, 0 < a → islandOneDemePairTimeLaw M ≠ FoldedCounts.exponential a := by
  obtain ⟨h1pos, h1lt, h2gt, _, _⟩ := islandPairLam_props hM
  obtain ⟨hw0, hw1⟩ := islandOneDemePairWeight_bounds hM
  exact twoExpMixture_ne_exponential hw0 hw1 h1pos (by linarith) (by linarith)

theorem islandStationaryPairTimeLaw_ne_exponential {M : ℝ} (hM : 0 < M) :
    ∀ a : ℝ, 0 < a → islandStationaryPairTimeLaw M ≠ FoldedCounts.exponential a := by
  obtain ⟨h1pos, h1lt, h2gt, _, _⟩ := islandPairLam_props hM
  obtain ⟨hw0, hw1⟩ := islandStationaryPairWeight_bounds hM
  exact twoExpMixture_ne_exponential hw0 hw1 h1pos (by linarith) (by linarith)

theorem islandOneDemePairTimeLaw_ne_stationary {M : ℝ} (hM : 0 < M) :
    islandOneDemePairTimeLaw M ≠ islandStationaryPairTimeLaw M := by
  intro heq
  obtain ⟨h1pos, h1lt, h2gt, _, _⟩ := islandPairLam_props hM
  obtain ⟨hw10, hw11⟩ := islandOneDemePairWeight_bounds hM
  obtain ⟨hw20, hw21⟩ := islandStationaryPairWeight_bounds hM
  have hI1 := congrArg (fun μ : Measure ℝ => μ.real (Set.Ioi (1 : ℝ))) heq
  change (twoExpMixture (islandOneDemePairWeight M) (islandPairLam1 M) (islandPairLam2 M)).real
      (Set.Ioi (1 : ℝ)) =
    (twoExpMixture (islandStationaryPairWeight M) (islandPairLam1 M) (islandPairLam2 M)).real
      (Set.Ioi (1 : ℝ)) at hI1
  rw [twoExpMixture_real_Ioi hw10.le hw11.le h1pos (by linarith) zero_le_one,
    twoExpMixture_real_Ioi hw20.le hw21.le h1pos (by linarith) zero_le_one] at hI1
  have hwlt : islandOneDemePairWeight M < islandStationaryPairWeight M := by
    unfold islandOneDemePairWeight islandStationaryPairWeight
    exact div_lt_div_of_pos_right (by linarith) (by linarith)
  have hexp_lt : Real.exp (-islandPairLam2 M * 1) < Real.exp (-islandPairLam1 M * 1) :=
    Real.exp_lt_exp.mpr (by linarith)
  nlinarith

def seedBankCharPoly (x : ℝ) : ℝ := x ^ 3 - 7 * x ^ 2 + 12 * x - 2

private lemma seedBankCharPoly_continuous : Continuous seedBankCharPoly := by
  unfold seedBankCharPoly; fun_prop

lemma exists_seedBankPairLam1 :
    ∃ x : ℝ, 0 < x ∧ x < 1 / 2 ∧ seedBankCharPoly x = 0 := by
  have h0 : seedBankCharPoly 0 = -2 := by unfold seedBankCharPoly; norm_num
  have h1 : seedBankCharPoly (1 / 2) = 19 / 8 := by unfold seedBankCharPoly; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (seedBankCharPoly 0) (seedBankCharPoly (1 / 2)) := by
    rw [h0, h1]; constructor <;> norm_num
  obtain ⟨x, hx, hpx⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    seedBankCharPoly_continuous.continuousOn hmem
  have hx0 : x ≠ 0 := fun h => by rw [h, h0] at hpx; norm_num at hpx
  have hx1 : x ≠ 1 / 2 := fun h => by rw [h, h1] at hpx; norm_num at hpx
  exact ⟨x, lt_of_le_of_ne hx.1 hx0.symm, lt_of_le_of_ne hx.2 hx1, hpx⟩

lemma exists_seedBankPairLam2 :
    ∃ x : ℝ, 2 < x ∧ x < 3 ∧ seedBankCharPoly x = 0 := by
  have h2 : seedBankCharPoly 2 = 2 := by unfold seedBankCharPoly; norm_num
  have h3 : seedBankCharPoly 3 = -2 := by unfold seedBankCharPoly; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (seedBankCharPoly 3) (seedBankCharPoly 2) := by
    rw [h2, h3]; constructor <;> norm_num
  obtain ⟨x, hx, hpx⟩ := intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 3)
    seedBankCharPoly_continuous.continuousOn hmem
  have hx2 : x ≠ 2 := fun h => by rw [h, h2] at hpx; norm_num at hpx
  have hx3 : x ≠ 3 := fun h => by rw [h, h3] at hpx; norm_num at hpx
  exact ⟨x, lt_of_le_of_ne hx.1 hx2.symm, lt_of_le_of_ne hx.2 hx3, hpx⟩

lemma exists_seedBankPairLam3 :
    ∃ x : ℝ, 4 < x ∧ x < 5 ∧ seedBankCharPoly x = 0 := by
  have h4 : seedBankCharPoly 4 = -2 := by unfold seedBankCharPoly; norm_num
  have h5 : seedBankCharPoly 5 = 8 := by unfold seedBankCharPoly; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (seedBankCharPoly 4) (seedBankCharPoly 5) := by
    rw [h4, h5]; constructor <;> norm_num
  obtain ⟨x, hx, hpx⟩ := intermediate_value_Icc (by norm_num : (4 : ℝ) ≤ 5)
    seedBankCharPoly_continuous.continuousOn hmem
  have hx4 : x ≠ 4 := fun h => by rw [h, h4] at hpx; norm_num at hpx
  have hx5 : x ≠ 5 := fun h => by rw [h, h5] at hpx; norm_num at hpx
  exact ⟨x, lt_of_le_of_ne hx.1 hx4.symm, lt_of_le_of_ne hx.2 hx5, hpx⟩

def seedBankPairLam1 : ℝ := Classical.choose exists_seedBankPairLam1

def seedBankPairLam2 : ℝ := Classical.choose exists_seedBankPairLam2

def seedBankPairLam3 : ℝ := Classical.choose exists_seedBankPairLam3

lemma seedBankPairLam1_spec :
    0 < seedBankPairLam1 ∧ seedBankPairLam1 < 1 / 2 ∧ seedBankCharPoly seedBankPairLam1 = 0 :=
  Classical.choose_spec exists_seedBankPairLam1

lemma seedBankPairLam2_spec :
    2 < seedBankPairLam2 ∧ seedBankPairLam2 < 3 ∧ seedBankCharPoly seedBankPairLam2 = 0 :=
  Classical.choose_spec exists_seedBankPairLam2

lemma seedBankPairLam3_spec :
    4 < seedBankPairLam3 ∧ seedBankPairLam3 < 5 ∧ seedBankCharPoly seedBankPairLam3 = 0 :=
  Classical.choose_spec exists_seedBankPairLam3

lemma seedBankPairLam_vieta :
    seedBankPairLam1 + seedBankPairLam2 + seedBankPairLam3 = 7 ∧
    seedBankPairLam1 * seedBankPairLam2 + seedBankPairLam1 * seedBankPairLam3 +
      seedBankPairLam2 * seedBankPairLam3 = 12 ∧
    seedBankPairLam1 * seedBankPairLam2 * seedBankPairLam3 = 2 := by
  obtain ⟨h1l, h1u, hp1⟩ := seedBankPairLam1_spec
  obtain ⟨h2l, h2u, hp2⟩ := seedBankPairLam2_spec
  obtain ⟨h3l, h3u, hp3⟩ := seedBankPairLam3_spec
  unfold seedBankCharPoly at hp1 hp2 hp3
  set l1 := seedBankPairLam1
  set l2 := seedBankPairLam2
  set l3 := seedBankPairLam3
  have hq12 : l1 ^ 2 + l1 * l2 + l2 ^ 2 - 7 * (l1 + l2) + 12 = 0 := by
    have hfac : (l1 - l2) * (l1 ^ 2 + l1 * l2 + l2 ^ 2 - 7 * (l1 + l2) + 12) = 0 := by
      nlinarith [hp1, hp2]
    exact (mul_eq_zero.mp hfac).resolve_left (by linarith)
  have hq13 : l1 ^ 2 + l1 * l3 + l3 ^ 2 - 7 * (l1 + l3) + 12 = 0 := by
    have hfac : (l1 - l3) * (l1 ^ 2 + l1 * l3 + l3 ^ 2 - 7 * (l1 + l3) + 12) = 0 := by
      nlinarith [hp1, hp3]
    exact (mul_eq_zero.mp hfac).resolve_left (by linarith)
  have hsum : l1 + l2 + l3 = 7 := by
    have hfac : (l2 - l3) * (l1 + l2 + l3 - 7) = 0 := by nlinarith [hq12, hq13]
    linarith [(mul_eq_zero.mp hfac).resolve_left (by linarith)]
  have hpair : l1 * l2 + l1 * l3 + l2 * l3 = 12 := by nlinarith [hsum, hq12]
  have hprod : l1 * l2 * l3 = 2 := by nlinarith [hsum, hpair, hp1]
  exact ⟨hsum, hpair, hprod⟩

def seedBankActiveWeight (l a b : ℝ) : ℝ :=
  (l ^ 2 - 4 * l + 2) / (l * (l - a) * (l - b))

def seedBankStationaryWeight (l a b : ℝ) : ℝ :=
  ((l - 2) * (l - 4)) / (4 * l * (l - a) * (l - b))

private lemma seedBankActiveWeights_props :
    0 < seedBankActiveWeight seedBankPairLam1 seedBankPairLam2 seedBankPairLam3 ∧
    0 < seedBankActiveWeight seedBankPairLam2 seedBankPairLam1 seedBankPairLam3 ∧
    0 < seedBankActiveWeight seedBankPairLam3 seedBankPairLam1 seedBankPairLam2 ∧
    seedBankActiveWeight seedBankPairLam1 seedBankPairLam2 seedBankPairLam3 +
      seedBankActiveWeight seedBankPairLam2 seedBankPairLam1 seedBankPairLam3 +
      seedBankActiveWeight seedBankPairLam3 seedBankPairLam1 seedBankPairLam2 = 1 := by
  obtain ⟨h1l, h1u, _⟩ := seedBankPairLam1_spec
  obtain ⟨h2l, h2u, _⟩ := seedBankPairLam2_spec
  obtain ⟨h3l, h3u, _⟩ := seedBankPairLam3_spec
  obtain ⟨_, _, hprod⟩ := seedBankPairLam_vieta
  set l1 := seedBankPairLam1
  set l2 := seedBankPairLam2
  set l3 := seedBankPairLam3
  have hw1 : 0 < seedBankActiveWeight l1 l2 l3 := by
    unfold seedBankActiveWeight
    exact div_pos (by nlinarith)
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h1l (by linarith)) (by linarith))
  have hw2 : 0 < seedBankActiveWeight l2 l1 l3 := by
    unfold seedBankActiveWeight
    exact div_pos_of_neg_of_neg (by nlinarith)
      (mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith))
  have hw3 : 0 < seedBankActiveWeight l3 l1 l2 := by
    unfold seedBankActiveWeight
    exact div_pos (by nlinarith)
      (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
  have hsum : seedBankActiveWeight l1 l2 l3 + seedBankActiveWeight l2 l1 l3 +
      seedBankActiveWeight l3 l1 l2 = 1 := by
    unfold seedBankActiveWeight
    have hl1 : l1 ≠ 0 := by linarith
    have hl2 : l2 ≠ 0 := by linarith
    have hl3 : l3 ≠ 0 := by linarith
    have h12 : l1 - l2 ≠ 0 := by linarith
    have h13 : l1 - l3 ≠ 0 := by linarith
    have h21 : l2 - l1 ≠ 0 := by linarith
    have h23 : l2 - l3 ≠ 0 := by linarith
    have h31 : l3 - l1 ≠ 0 := by linarith
    have h32 : l3 - l2 ≠ 0 := by linarith
    have htot : (l1 ^ 2 - 4 * l1 + 2) / (l1 * (l1 - l2) * (l1 - l3)) +
        (l2 ^ 2 - 4 * l2 + 2) / (l2 * (l2 - l1) * (l2 - l3)) +
        (l3 ^ 2 - 4 * l3 + 2) / (l3 * (l3 - l1) * (l3 - l2)) = 2 / (l1 * l2 * l3) := by
      field_simp
      ring
    rw [htot, hprod]
    norm_num
  exact ⟨hw1, hw2, hw3, hsum⟩

private lemma seedBankStationaryWeights_props :
    0 < seedBankStationaryWeight seedBankPairLam1 seedBankPairLam2 seedBankPairLam3 ∧
    0 < seedBankStationaryWeight seedBankPairLam2 seedBankPairLam1 seedBankPairLam3 ∧
    0 < seedBankStationaryWeight seedBankPairLam3 seedBankPairLam1 seedBankPairLam2 ∧
    seedBankStationaryWeight seedBankPairLam1 seedBankPairLam2 seedBankPairLam3 +
      seedBankStationaryWeight seedBankPairLam2 seedBankPairLam1 seedBankPairLam3 +
      seedBankStationaryWeight seedBankPairLam3 seedBankPairLam1 seedBankPairLam2 = 1 := by
  obtain ⟨h1l, h1u, _⟩ := seedBankPairLam1_spec
  obtain ⟨h2l, h2u, _⟩ := seedBankPairLam2_spec
  obtain ⟨h3l, h3u, _⟩ := seedBankPairLam3_spec
  obtain ⟨_, _, hprod⟩ := seedBankPairLam_vieta
  set l1 := seedBankPairLam1
  set l2 := seedBankPairLam2
  set l3 := seedBankPairLam3
  have hw1 : 0 < seedBankStationaryWeight l1 l2 l3 := by
    unfold seedBankStationaryWeight
    exact div_pos (by nlinarith)
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith))
  have hw2 : 0 < seedBankStationaryWeight l2 l1 l3 := by
    unfold seedBankStationaryWeight
    exact div_pos_of_neg_of_neg (by nlinarith)
      (mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith))
  have hw3 : 0 < seedBankStationaryWeight l3 l1 l2 := by
    unfold seedBankStationaryWeight
    exact div_pos (by nlinarith)
      (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
  have hsum : seedBankStationaryWeight l1 l2 l3 + seedBankStationaryWeight l2 l1 l3 +
      seedBankStationaryWeight l3 l1 l2 = 1 := by
    unfold seedBankStationaryWeight
    have hl1 : l1 ≠ 0 := by linarith
    have hl2 : l2 ≠ 0 := by linarith
    have hl3 : l3 ≠ 0 := by linarith
    have h12 : l1 - l2 ≠ 0 := by linarith
    have h13 : l1 - l3 ≠ 0 := by linarith
    have h21 : l2 - l1 ≠ 0 := by linarith
    have h23 : l2 - l3 ≠ 0 := by linarith
    have h31 : l3 - l1 ≠ 0 := by linarith
    have h32 : l3 - l2 ≠ 0 := by linarith
    have htot : ((l1 - 2) * (l1 - 4)) / (4 * l1 * (l1 - l2) * (l1 - l3)) +
        ((l2 - 2) * (l2 - 4)) / (4 * l2 * (l2 - l1) * (l2 - l3)) +
        ((l3 - 2) * (l3 - 4)) / (4 * l3 * (l3 - l1) * (l3 - l2)) = 2 / (l1 * l2 * l3) := by
      field_simp
      ring
    rw [htot, hprod]
    norm_num
  exact ⟨hw1, hw2, hw3, hsum⟩

def seedBankActivePairTimeLaw : Measure ℝ :=
  threeExpMixture
    (seedBankActiveWeight seedBankPairLam1 seedBankPairLam2 seedBankPairLam3)
    (seedBankActiveWeight seedBankPairLam2 seedBankPairLam1 seedBankPairLam3)
    (seedBankActiveWeight seedBankPairLam3 seedBankPairLam1 seedBankPairLam2)
    seedBankPairLam1 seedBankPairLam2 seedBankPairLam3

def seedBankStationaryPairTimeLaw : Measure ℝ :=
  threeExpMixture
    (seedBankStationaryWeight seedBankPairLam1 seedBankPairLam2 seedBankPairLam3)
    (seedBankStationaryWeight seedBankPairLam2 seedBankPairLam1 seedBankPairLam3)
    (seedBankStationaryWeight seedBankPairLam3 seedBankPairLam1 seedBankPairLam2)
    seedBankPairLam1 seedBankPairLam2 seedBankPairLam3

lemma seedBankActivePairTimeLaw_isProb : IsProbabilityMeasure seedBankActivePairTimeLaw := by
  obtain ⟨hw1, hw2, hw3, hsum⟩ := seedBankActiveWeights_props
  obtain ⟨h1l, _, _⟩ := seedBankPairLam1_spec
  obtain ⟨h2l, _, _⟩ := seedBankPairLam2_spec
  obtain ⟨h3l, _, _⟩ := seedBankPairLam3_spec
  exact threeExpMixture_isProb hw1.le hw2.le hw3.le hsum h1l (by linarith) (by linarith)

lemma seedBankStationaryPairTimeLaw_isProb :
    IsProbabilityMeasure seedBankStationaryPairTimeLaw := by
  obtain ⟨hw1, hw2, hw3, hsum⟩ := seedBankStationaryWeights_props
  obtain ⟨h1l, _, _⟩ := seedBankPairLam1_spec
  obtain ⟨h2l, _, _⟩ := seedBankPairLam2_spec
  obtain ⟨h3l, _, _⟩ := seedBankPairLam3_spec
  exact threeExpMixture_isProb hw1.le hw2.le hw3.le hsum h1l (by linarith) (by linarith)

theorem seedBankActivePairTimeLaw_ne_exponential :
    ∀ a : ℝ, 0 < a → seedBankActivePairTimeLaw ≠ FoldedCounts.exponential a := by
  obtain ⟨hw1, hw2, hw3, hsum⟩ := seedBankActiveWeights_props
  obtain ⟨h1l, h1u, _⟩ := seedBankPairLam1_spec
  obtain ⟨h2l, h2u, _⟩ := seedBankPairLam2_spec
  obtain ⟨h3l, _, _⟩ := seedBankPairLam3_spec
  exact threeExpMixture_ne_exponential hw1 hw2 hw3 hsum h1l (by linarith) (by linarith)

theorem seedBankStationaryPairTimeLaw_ne_exponential :
    ∀ a : ℝ, 0 < a → seedBankStationaryPairTimeLaw ≠ FoldedCounts.exponential a := by
  obtain ⟨hw1, hw2, hw3, hsum⟩ := seedBankStationaryWeights_props
  obtain ⟨h1l, h1u, _⟩ := seedBankPairLam1_spec
  obtain ⟨h2l, h2u, _⟩ := seedBankPairLam2_spec
  obtain ⟨h3l, _, _⟩ := seedBankPairLam3_spec
  exact threeExpMixture_ne_exponential hw1 hw2 hw3 hsum h1l (by linarith) (by linarith)

def cumHazard (lam : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, lam u

def inhomPairSurvival (lam : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-cumHazard lam t)

def inhomPairDensity (lam : ℝ → ℝ) (t : ℝ) : ℝ :=
  lam t * Real.exp (-cumHazard lam t)

def inhomPairTimeLaw (lam : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
    (fun t => ENNReal.ofReal (inhomPairDensity lam t))

theorem cumHazard_neutralHazard_eq_neg_log {S f : ℝ → ℝ}
    (hS0 : S 0 = 1) (hSpos : ∀ u : ℝ, 0 < S u)
    (hderiv : ∀ u : ℝ, HasDerivAt S (-f u) u) (hfcont : Continuous f) (t : ℝ) :
    cumHazard (neutralHazard S f) t = -Real.log (S t) := by
  have hScont : Continuous S := continuous_iff_continuousAt.mpr fun u => (hderiv u).continuousAt
  have hlamCont : Continuous (neutralHazard S f) :=
    hfcont.div hScont (fun u => ne_of_gt (hSpos u))
  have hF : ∀ u ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun x => -Real.log (S x)) (neutralHazard S f u) u := by
    intro u _
    have hlog := (hderiv u).log (ne_of_gt (hSpos u))
    have hneg := hlog.neg
    have heq : -(-f u / S u) = neutralHazard S f u := by
      unfold neutralHazard; ring
    rwa [heq] at hneg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hlamCont.intervalIntegrable 0 t)
  change ∫ u in (0 : ℝ)..t, neutralHazard S f u = -Real.log (S t)
  rw [hftc, hS0, Real.log_one, neg_zero, sub_zero]

theorem inhomPairSurvival_neutralHazard_eq {S f : ℝ → ℝ}
    (hS0 : S 0 = 1) (hSpos : ∀ u : ℝ, 0 < S u)
    (hderiv : ∀ u : ℝ, HasDerivAt S (-f u) u) (hfcont : Continuous f)
    {t : ℝ} (ht : 0 ≤ t) :
    inhomPairSurvival (neutralHazard S f) t = S t := by
  have hScont : Continuous S := continuous_iff_continuousAt.mpr fun u => (hderiv u).continuousAt
  have hlamCont : Continuous (neutralHazard S f) :=
    hfcont.div hScont (fun u => ne_of_gt (hSpos u))
  have hH0 : cumHazard (neutralHazard S f) 0 = 0 := by
    unfold cumHazard
    exact intervalIntegral.integral_same
  have hHderiv : ∀ u ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt (cumHazard (neutralHazard S f)) (neutralHazard S f u) u := by
    intro u _
    exact intervalIntegral.integral_hasDerivAt_right
      (hlamCont.intervalIntegrable 0 u)
      (hlamCont.stronglyMeasurableAtFilter volume (nhds u))
      hlamCont.continuousAt
  exact (hazard_matched_survival_eq_exp ht hS0 hH0
    (fun u _ => hSpos u) (fun u _ => hderiv u) hHderiv).symm

lemma inhomPairDensity_neutralHazard_eq {S f : ℝ → ℝ}
    (hS0 : S 0 = 1) (hSpos : ∀ u : ℝ, 0 < S u)
    (hderiv : ∀ u : ℝ, HasDerivAt S (-f u) u) (hfcont : Continuous f)
    {t : ℝ} (ht : 0 ≤ t) :
    inhomPairDensity (neutralHazard S f) t = f t := by
  change neutralHazard S f t * inhomPairSurvival (neutralHazard S f) t = f t
  rw [inhomPairSurvival_neutralHazard_eq hS0 hSpos hderiv hfcont ht]
  unfold neutralHazard
  exact div_mul_cancel₀ (f t) (ne_of_gt (hSpos t))

theorem inhomPairTimeLaw_neutralHazard_eq_withDensity {S f : ℝ → ℝ}
    (hS0 : S 0 = 1) (hSpos : ∀ u : ℝ, 0 < S u)
    (hderiv : ∀ u : ℝ, HasDerivAt S (-f u) u) (hfcont : Continuous f) :
    inhomPairTimeLaw (neutralHazard S f) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun t => ENNReal.ofReal (f t)) := by
  unfold inhomPairTimeLaw
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [inhomPairDensity_neutralHazard_eq hS0 hSpos hderiv hfcont (le_of_lt ht)]

def twoExpSurvival (w lam1 lam2 t : ℝ) : ℝ :=
  w * Real.exp (-lam1 * t) + (1 - w) * Real.exp (-lam2 * t)

def twoExpDensity (w lam1 lam2 t : ℝ) : ℝ :=
  w * lam1 * Real.exp (-lam1 * t) + (1 - w) * lam2 * Real.exp (-lam2 * t)

def twoExpIicrHazard (w lam1 lam2 : ℝ) : ℝ → ℝ :=
  neutralHazard (twoExpSurvival w lam1 lam2) (twoExpDensity w lam1 lam2)

private lemma twoExpSurvival_hasDerivAt (w lam1 lam2 u : ℝ) :
    HasDerivAt (twoExpSurvival w lam1 lam2) (-twoExpDensity w lam1 lam2 u) u := by
  have hd1 : HasDerivAt (fun t => w * Real.exp (-lam1 * t))
      (w * (Real.exp (-lam1 * u) * -lam1)) u := by
    have hl : HasDerivAt (fun t => -lam1 * t) (-lam1) u := by
      simpa using (hasDerivAt_id u).const_mul (-lam1)
    exact (hl.exp).const_mul w
  have hd2 : HasDerivAt (fun t => (1 - w) * Real.exp (-lam2 * t))
      ((1 - w) * (Real.exp (-lam2 * u) * -lam2)) u := by
    have hl : HasDerivAt (fun t => -lam2 * t) (-lam2) u := by
      simpa using (hasDerivAt_id u).const_mul (-lam2)
    exact (hl.exp).const_mul (1 - w)
  have hadd := hd1.add hd2
  have hval : w * (Real.exp (-lam1 * u) * -lam1) +
      (1 - w) * (Real.exp (-lam2 * u) * -lam2) = -twoExpDensity w lam1 lam2 u := by
    unfold twoExpDensity; ring
  rwa [hval] at hadd

private lemma twoExpSurvival_pos {w lam1 lam2 : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (u : ℝ) :
    0 < twoExpSurvival w lam1 lam2 u := by
  unfold twoExpSurvival
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  positivity

private lemma twoExpMixture_eq_withDensity {w lam1 lam2 : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (h1 : 0 < lam1) (h2 : 0 < lam2) :
    twoExpMixture w lam1 lam2 =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun t => ENNReal.ofReal (twoExpDensity w lam1 lam2 t)) := by
  unfold twoExpMixture FoldedCounts.exponential
  rw [← withDensity_smul' _ _ (by simp), ← withDensity_smul' _ _ (by simp)]
  have hm1 : Measurable (ENNReal.ofReal w •
      fun t : ℝ => ENNReal.ofReal (lam1 * Real.exp (-lam1 * t))) := by fun_prop
  rw [← withDensity_add_left hm1]
  congr 1
  funext t
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have he1 : 0 ≤ w * lam1 * Real.exp (-lam1 * t) := by positivity
  have he2 : 0 ≤ (1 - w) * lam2 * Real.exp (-lam2 * t) := by
    have h1w : 0 ≤ 1 - w := sub_nonneg.mpr hw1
    positivity
  rw [← ENNReal.ofReal_mul hw0, ← ENNReal.ofReal_mul (sub_nonneg.mpr hw1)]
  have hmul1 : w * (lam1 * Real.exp (-lam1 * t)) = w * lam1 * Real.exp (-lam1 * t) := by ring
  have hmul2 : (1 - w) * (lam2 * Real.exp (-lam2 * t)) =
      (1 - w) * lam2 * Real.exp (-lam2 * t) := by ring
  rw [hmul1, hmul2, ← ENNReal.ofReal_add he1 he2]
  rfl

theorem twoExpIicr_cumHazard_eq {w lam1 lam2 : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (t : ℝ) :
    cumHazard (twoExpIicrHazard w lam1 lam2) t = -Real.log (twoExpSurvival w lam1 lam2 t) :=
  cumHazard_neutralHazard_eq_neg_log (by simp [twoExpSurvival])
    (twoExpSurvival_pos hw0 hw1) (twoExpSurvival_hasDerivAt w lam1 lam2)
    (by unfold twoExpDensity; fun_prop) t

theorem twoExpIicr_survival_eq {w lam1 lam2 : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    inhomPairSurvival (twoExpIicrHazard w lam1 lam2) t = twoExpSurvival w lam1 lam2 t :=
  inhomPairSurvival_neutralHazard_eq (by simp [twoExpSurvival])
    (twoExpSurvival_pos hw0 hw1) (twoExpSurvival_hasDerivAt w lam1 lam2)
    (by unfold twoExpDensity; fun_prop) ht

theorem inhomPairTimeLaw_twoExpIicr_eq {w lam1 lam2 : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (h1 : 0 < lam1) (h2 : 0 < lam2) :
    inhomPairTimeLaw (twoExpIicrHazard w lam1 lam2) = twoExpMixture w lam1 lam2 := by
  rw [twoExpMixture_eq_withDensity hw0.le hw1.le h1 h2]
  exact inhomPairTimeLaw_neutralHazard_eq_withDensity (by simp [twoExpSurvival])
    (twoExpSurvival_pos hw0 hw1) (twoExpSurvival_hasDerivAt w lam1 lam2)
    (by unfold twoExpDensity; fun_prop)

def threeExpSurvival (w1 w2 w3 lam1 lam2 lam3 t : ℝ) : ℝ :=
  w1 * Real.exp (-lam1 * t) + w2 * Real.exp (-lam2 * t) + w3 * Real.exp (-lam3 * t)

def threeExpDensity (w1 w2 w3 lam1 lam2 lam3 t : ℝ) : ℝ :=
  w1 * lam1 * Real.exp (-lam1 * t) + w2 * lam2 * Real.exp (-lam2 * t) +
  w3 * lam3 * Real.exp (-lam3 * t)

def threeExpIicrHazard (w1 w2 w3 lam1 lam2 lam3 : ℝ) : ℝ → ℝ :=
  neutralHazard (threeExpSurvival w1 w2 w3 lam1 lam2 lam3)
    (threeExpDensity w1 w2 w3 lam1 lam2 lam3)

private lemma threeExpSurvival_hasDerivAt (w1 w2 w3 lam1 lam2 lam3 u : ℝ) :
    HasDerivAt (threeExpSurvival w1 w2 w3 lam1 lam2 lam3)
      (-threeExpDensity w1 w2 w3 lam1 lam2 lam3 u) u := by
  have hd1 : HasDerivAt (fun t => w1 * Real.exp (-lam1 * t))
      (w1 * (Real.exp (-lam1 * u) * -lam1)) u := by
    have hl : HasDerivAt (fun t => -lam1 * t) (-lam1) u := by
      simpa using (hasDerivAt_id u).const_mul (-lam1)
    exact (hl.exp).const_mul w1
  have hd2 : HasDerivAt (fun t => w2 * Real.exp (-lam2 * t))
      (w2 * (Real.exp (-lam2 * u) * -lam2)) u := by
    have hl : HasDerivAt (fun t => -lam2 * t) (-lam2) u := by
      simpa using (hasDerivAt_id u).const_mul (-lam2)
    exact (hl.exp).const_mul w2
  have hd3 : HasDerivAt (fun t => w3 * Real.exp (-lam3 * t))
      (w3 * (Real.exp (-lam3 * u) * -lam3)) u := by
    have hl : HasDerivAt (fun t => -lam3 * t) (-lam3) u := by
      simpa using (hasDerivAt_id u).const_mul (-lam3)
    exact (hl.exp).const_mul w3
  have hadd := (hd1.add hd2).add hd3
  have hval : w1 * (Real.exp (-lam1 * u) * -lam1) + w2 * (Real.exp (-lam2 * u) * -lam2) +
      w3 * (Real.exp (-lam3 * u) * -lam3) = -threeExpDensity w1 w2 w3 lam1 lam2 lam3 u := by
    unfold threeExpDensity; ring
  rwa [hval] at hadd

private lemma threeExpSurvival_pos {w1 w2 w3 lam1 lam2 lam3 : ℝ}
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3) (u : ℝ) :
    0 < threeExpSurvival w1 w2 w3 lam1 lam2 lam3 u := by
  unfold threeExpSurvival
  positivity

private lemma threeExpMixture_eq_withDensity {w1 w2 w3 lam1 lam2 lam3 : ℝ}
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) :
    threeExpMixture w1 w2 w3 lam1 lam2 lam3 =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun t => ENNReal.ofReal (threeExpDensity w1 w2 w3 lam1 lam2 lam3 t)) := by
  unfold threeExpMixture FoldedCounts.exponential
  rw [← withDensity_smul' _ _ (by simp), ← withDensity_smul' _ _ (by simp),
    ← withDensity_smul' _ _ (by simp)]
  have hm1 : Measurable (ENNReal.ofReal w1 •
      fun t : ℝ => ENNReal.ofReal (lam1 * Real.exp (-lam1 * t))) := by fun_prop
  have hm2 : Measurable (ENNReal.ofReal w2 •
      fun t : ℝ => ENNReal.ofReal (lam2 * Real.exp (-lam2 * t))) := by fun_prop
  rw [← withDensity_add_left hm1, ← withDensity_add_left (hm1.add hm2)]
  congr 1
  funext t
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have he1 : 0 ≤ w1 * lam1 * Real.exp (-lam1 * t) := by positivity
  have he2 : 0 ≤ w2 * lam2 * Real.exp (-lam2 * t) := by positivity
  have he3 : 0 ≤ w3 * lam3 * Real.exp (-lam3 * t) := by positivity
  rw [← ENNReal.ofReal_mul hw1, ← ENNReal.ofReal_mul hw2, ← ENNReal.ofReal_mul hw3]
  have hmul1 : w1 * (lam1 * Real.exp (-lam1 * t)) = w1 * lam1 * Real.exp (-lam1 * t) := by ring
  have hmul2 : w2 * (lam2 * Real.exp (-lam2 * t)) = w2 * lam2 * Real.exp (-lam2 * t) := by ring
  have hmul3 : w3 * (lam3 * Real.exp (-lam3 * t)) = w3 * lam3 * Real.exp (-lam3 * t) := by ring
  rw [hmul1, hmul2, hmul3, ← ENNReal.ofReal_add he1 he2,
    ← ENNReal.ofReal_add (add_nonneg he1 he2) he3]
  rfl

theorem threeExpIicr_cumHazard_eq {w1 w2 w3 lam1 lam2 lam3 : ℝ}
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3) (hsum : w1 + w2 + w3 = 1) (t : ℝ) :
    cumHazard (threeExpIicrHazard w1 w2 w3 lam1 lam2 lam3) t =
      -Real.log (threeExpSurvival w1 w2 w3 lam1 lam2 lam3 t) :=
  cumHazard_neutralHazard_eq_neg_log (by simp [threeExpSurvival, hsum])
    (threeExpSurvival_pos hw1 hw2 hw3)
    (threeExpSurvival_hasDerivAt w1 w2 w3 lam1 lam2 lam3)
    (by unfold threeExpDensity; fun_prop) t

theorem threeExpIicr_survival_eq {w1 w2 w3 lam1 lam2 lam3 : ℝ}
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3) (hsum : w1 + w2 + w3 = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    inhomPairSurvival (threeExpIicrHazard w1 w2 w3 lam1 lam2 lam3) t =
      threeExpSurvival w1 w2 w3 lam1 lam2 lam3 t :=
  inhomPairSurvival_neutralHazard_eq (by simp [threeExpSurvival, hsum])
    (threeExpSurvival_pos hw1 hw2 hw3)
    (threeExpSurvival_hasDerivAt w1 w2 w3 lam1 lam2 lam3)
    (by unfold threeExpDensity; fun_prop) ht

theorem inhomPairTimeLaw_threeExpIicr_eq {w1 w2 w3 lam1 lam2 lam3 : ℝ}
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3) (hsum : w1 + w2 + w3 = 1)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) :
    inhomPairTimeLaw (threeExpIicrHazard w1 w2 w3 lam1 lam2 lam3) =
      threeExpMixture w1 w2 w3 lam1 lam2 lam3 := by
  rw [threeExpMixture_eq_withDensity hw1.le hw2.le hw3.le h1 h2 h3]
  exact inhomPairTimeLaw_neutralHazard_eq_withDensity (by simp [threeExpSurvival, hsum])
    (threeExpSurvival_pos hw1 hw2 hw3)
    (threeExpSurvival_hasDerivAt w1 w2 w3 lam1 lam2 lam3)
    (by unfold threeExpDensity; fun_prop)

def islandOneDemeIicrHazard (M : ℝ) : ℝ → ℝ :=
  twoExpIicrHazard (islandOneDemePairWeight M) (islandPairLam1 M) (islandPairLam2 M)

def islandStationaryIicrHazard (M : ℝ) : ℝ → ℝ :=
  twoExpIicrHazard (islandStationaryPairWeight M) (islandPairLam1 M) (islandPairLam2 M)

def seedBankActiveIicrHazard : ℝ → ℝ :=
  threeExpIicrHazard
    (seedBankActiveWeight seedBankPairLam1 seedBankPairLam2 seedBankPairLam3)
    (seedBankActiveWeight seedBankPairLam2 seedBankPairLam1 seedBankPairLam3)
    (seedBankActiveWeight seedBankPairLam3 seedBankPairLam1 seedBankPairLam2)
    seedBankPairLam1 seedBankPairLam2 seedBankPairLam3

def seedBankStationaryIicrHazard : ℝ → ℝ :=
  threeExpIicrHazard
    (seedBankStationaryWeight seedBankPairLam1 seedBankPairLam2 seedBankPairLam3)
    (seedBankStationaryWeight seedBankPairLam2 seedBankPairLam1 seedBankPairLam3)
    (seedBankStationaryWeight seedBankPairLam3 seedBankPairLam1 seedBankPairLam2)
    seedBankPairLam1 seedBankPairLam2 seedBankPairLam3

theorem islandOneDemeIicr_survival_eq {M : ℝ} (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    inhomPairSurvival (islandOneDemeIicrHazard M) t =
      (islandOneDemePairTimeLaw M).real (Set.Ioi t) := by
  obtain ⟨h1pos, _, h2gt, _, _⟩ := islandPairLam_props hM
  obtain ⟨hw0, hw1⟩ := islandOneDemePairWeight_bounds hM
  rw [islandOneDemeIicrHazard, twoExpIicr_survival_eq hw0 hw1 ht,
    islandOneDemePairTimeLaw, twoExpMixture_real_Ioi hw0.le hw1.le h1pos (by linarith) ht]
  rfl

theorem islandStationaryIicr_survival_eq {M : ℝ} (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    inhomPairSurvival (islandStationaryIicrHazard M) t =
      (islandStationaryPairTimeLaw M).real (Set.Ioi t) := by
  obtain ⟨h1pos, _, h2gt, _, _⟩ := islandPairLam_props hM
  obtain ⟨hw0, hw1⟩ := islandStationaryPairWeight_bounds hM
  rw [islandStationaryIicrHazard, twoExpIicr_survival_eq hw0 hw1 ht,
    islandStationaryPairTimeLaw, twoExpMixture_real_Ioi hw0.le hw1.le h1pos (by linarith) ht]
  rfl

theorem seedBankActiveIicr_survival_eq {t : ℝ} (ht : 0 ≤ t) :
    inhomPairSurvival seedBankActiveIicrHazard t =
      seedBankActivePairTimeLaw.real (Set.Ioi t) := by
  obtain ⟨hw1, hw2, hw3, hsum⟩ := seedBankActiveWeights_props
  obtain ⟨h1l, _, _⟩ := seedBankPairLam1_spec
  obtain ⟨h2l, _, _⟩ := seedBankPairLam2_spec
  obtain ⟨h3l, _, _⟩ := seedBankPairLam3_spec
  rw [seedBankActiveIicrHazard, threeExpIicr_survival_eq hw1 hw2 hw3 hsum ht,
    seedBankActivePairTimeLaw,
    threeExpMixture_real_Ioi hw1.le hw2.le hw3.le h1l (by linarith) (by linarith) ht]
  rfl

theorem seedBankStationaryIicr_survival_eq {t : ℝ} (ht : 0 ≤ t) :
    inhomPairSurvival seedBankStationaryIicrHazard t =
      seedBankStationaryPairTimeLaw.real (Set.Ioi t) := by
  obtain ⟨hw1, hw2, hw3, hsum⟩ := seedBankStationaryWeights_props
  obtain ⟨h1l, _, _⟩ := seedBankPairLam1_spec
  obtain ⟨h2l, _, _⟩ := seedBankPairLam2_spec
  obtain ⟨h3l, _, _⟩ := seedBankPairLam3_spec
  rw [seedBankStationaryIicrHazard, threeExpIicr_survival_eq hw1 hw2 hw3 hsum ht,
    seedBankStationaryPairTimeLaw,
    threeExpMixture_real_Ioi hw1.le hw2.le hw3.le h1l (by linarith) (by linarith) ht]
  rfl

theorem inhomPairTimeLaw_islandOneDemeIicr_eq {M : ℝ} (hM : 0 < M) :
    inhomPairTimeLaw (islandOneDemeIicrHazard M) = islandOneDemePairTimeLaw M := by
  obtain ⟨h1pos, _, h2gt, _, _⟩ := islandPairLam_props hM
  obtain ⟨hw0, hw1⟩ := islandOneDemePairWeight_bounds hM
  exact inhomPairTimeLaw_twoExpIicr_eq hw0 hw1 h1pos (by linarith)

theorem inhomPairTimeLaw_islandStationaryIicr_eq {M : ℝ} (hM : 0 < M) :
    inhomPairTimeLaw (islandStationaryIicrHazard M) = islandStationaryPairTimeLaw M := by
  obtain ⟨h1pos, _, h2gt, _, _⟩ := islandPairLam_props hM
  obtain ⟨hw0, hw1⟩ := islandStationaryPairWeight_bounds hM
  exact inhomPairTimeLaw_twoExpIicr_eq hw0 hw1 h1pos (by linarith)

theorem inhomPairTimeLaw_seedBankActiveIicr_eq :
    inhomPairTimeLaw seedBankActiveIicrHazard = seedBankActivePairTimeLaw := by
  obtain ⟨hw1, hw2, hw3, hsum⟩ := seedBankActiveWeights_props
  obtain ⟨h1l, _, _⟩ := seedBankPairLam1_spec
  obtain ⟨h2l, _, _⟩ := seedBankPairLam2_spec
  obtain ⟨h3l, _, _⟩ := seedBankPairLam3_spec
  exact inhomPairTimeLaw_threeExpIicr_eq hw1 hw2 hw3 hsum h1l (by linarith) (by linarith)

theorem inhomPairTimeLaw_seedBankStationaryIicr_eq :
    inhomPairTimeLaw seedBankStationaryIicrHazard = seedBankStationaryPairTimeLaw := by
  obtain ⟨hw1, hw2, hw3, hsum⟩ := seedBankStationaryWeights_props
  obtain ⟨h1l, _, _⟩ := seedBankPairLam1_spec
  obtain ⟨h2l, _, _⟩ := seedBankPairLam2_spec
  obtain ⟨h3l, _, _⟩ := seedBankPairLam3_spec
  exact inhomPairTimeLaw_threeExpIicr_eq hw1 hw2 hw3 hsum h1l (by linarith) (by linarith)

lemma inhomPairTimeLaw_islandStationaryIicr_isProb {M : ℝ} (hM : 0 < M) :
    IsProbabilityMeasure (inhomPairTimeLaw (islandStationaryIicrHazard M)) := by
  rw [inhomPairTimeLaw_islandStationaryIicr_eq hM]
  exact islandStationaryPairTimeLaw_isProb hM

lemma inhomPairTimeLaw_seedBankStationaryIicr_isProb :
    IsProbabilityMeasure (inhomPairTimeLaw seedBankStationaryIicrHazard) := by
  rw [inhomPairTimeLaw_seedBankStationaryIicr_eq]
  exact seedBankStationaryPairTimeLaw_isProb

def exchangeableTripleRate (G : ExchangeableCoalescentGen) : ℝ :=
  G.r3 - (G.q3 0 1 + G.q3 0 2 + G.q3 1 2)

def exchangeablePairRate (G : ExchangeableCoalescentGen) : ℝ :=
  G.r3 - 2 * G.q3 0 1

lemma exchangeableTripleRate_nonneg (G : ExchangeableCoalescentGen) :
    0 ≤ exchangeableTripleRate G := by
  unfold exchangeableTripleRate
  linarith [G.q3_sum_le]

theorem exchangeablePairRate_eq_pair_add_triple (G : ExchangeableCoalescentGen) :
    exchangeablePairRate G = G.q3 0 1 + exchangeableTripleRate G := by
  unfold exchangeablePairRate exchangeableTripleRate
  have h01 : G.q3 0 1 = G.q3 1 2 := q3_offDiag_eq G (by decide)
  have h02 : G.q3 0 2 = G.q3 1 2 := q3_offDiag_eq G (by decide)
  linarith

lemma exchangeablePairRate_ge_div_three (G : ExchangeableCoalescentGen) :
    G.r3 / 3 ≤ exchangeablePairRate G := by
  unfold exchangeablePairRate
  have h01 : G.q3 0 1 = G.q3 1 2 := q3_offDiag_eq G (by decide)
  have h02 : G.q3 0 2 = G.q3 1 2 := q3_offDiag_eq G (by decide)
  linarith [G.q3_sum_le]

theorem exchangeablePairRate_pos (G : ExchangeableCoalescentGen) :
    0 < exchangeablePairRate G := by
  linarith [exchangeablePairRate_ge_div_three G, G.r3_pos]

theorem exchangeablePairRate_eq_q3_of_binary (G : ExchangeableCoalescentGen)
    (hbin : G.q3 0 1 + G.q3 0 2 + G.q3 1 2 = G.r3) :
    exchangeablePairRate G = G.q3 0 1 := by
  rw [exchangeablePairRate_eq_pair_add_triple]
  unfold exchangeableTripleRate
  linarith

theorem exchangeablePairRate_eq_q4_of_kingman (G : ExchangeableCoalescentGen)
    (hbin : G.q3 0 1 + G.q3 0 2 + G.q3 1 2 = G.r3)
    (hscale : G.q3 0 1 = G.q4 ⟨{0, 1}, by decide⟩) :
    exchangeablePairRate G = G.q4 ⟨{0, 1}, by decide⟩ := by
  rw [exchangeablePairRate_eq_q3_of_binary G hbin, hscale]

theorem exchangeablePairRate_eq_r3_of_star (G : ExchangeableCoalescentGen)
    (hstar : G.q3 0 1 = 0) :
    exchangeablePairRate G = G.r3 := by
  unfold exchangeablePairRate
  rw [hstar]
  ring

inductive FourLeafCoalescentModel
  | exchangeable (G : ExchangeableCoalescentGen)
      (hq4 : ∃ e : Pair4, 0 < G.q4 e)
      (hq3 : ∃ i j : Fin 3, i ≠ j ∧ 0 < G.q3 i j)
  | timeInhomExchangeable (lam : ℝ → ℝ)
      (hlam_prob : IsProbabilityMeasure (inhomPairTimeLaw lam))
      (G : ExchangeableCoalescentGen)
      (hq4 : ∃ e : Pair4, 0 < G.q4 e)
      (hq3 : ∃ i j : Fin 3, i ≠ j ∧ 0 < G.q3 i j)
  | islandOneDeme (M : ℝ) (hM : 0 < M)
  | islandStationary (M : ℝ) (hM : 0 < M)
  | seedBankActive
  | seedBankStationary

def fourLeafTreeLaw : FourLeafCoalescentModel → Law Bool
  | .exchangeable G hq4 hq3 =>
      bernoulliLaw (balancedProb (twoStepJumpProb G) / totalBinaryProb (twoStepJumpProb G))
        (by rw [xiCoalescent_balanced_prob_eq_one_third G hq4 hq3]; norm_num)
        (by rw [xiCoalescent_balanced_prob_eq_one_third G hq4 hq3]; norm_num)
  | .timeInhomExchangeable _ _ G hq4 hq3 =>
      bernoulliLaw (balancedProb (twoStepJumpProb G) / totalBinaryProb (twoStepJumpProb G))
        (by rw [xiCoalescent_balanced_prob_eq_one_third G hq4 hq3]; norm_num)
        (by rw [xiCoalescent_balanced_prob_eq_one_third G hq4 hq3]; norm_num)
  | .islandOneDeme M hM => islandTreeShapeLaw M hM .s4_40
  | .islandStationary M hM => islandStationaryTreeShapeLaw M hM
  | .seedBankActive => seedBankTreeShapeLaw .x4
  | .seedBankStationary => seedBankStationaryTreeShapeLaw

def fourLeafPairTimeLaw : FourLeafCoalescentModel → Measure ℝ
  | .exchangeable G _ _ => FoldedCounts.exponential (exchangeablePairRate G)
  | .timeInhomExchangeable lam _ _ _ _ => inhomPairTimeLaw lam
  | .islandOneDeme M _ => islandOneDemePairTimeLaw M
  | .islandStationary M _ => islandStationaryPairTimeLaw M
  | .seedBankActive => seedBankActivePairTimeLaw
  | .seedBankStationary => seedBankStationaryPairTimeLaw

lemma fourLeafPairTimeLaw_isProb (m : FourLeafCoalescentModel) :
    IsProbabilityMeasure (fourLeafPairTimeLaw m) := by
  cases m with
  | exchangeable G _ _ =>
    exact FoldedCounts.exponential_probability (exchangeablePairRate_pos G)
  | timeInhomExchangeable _ hprob _ _ _ => exact hprob
  | islandOneDeme _ hM => exact islandOneDemePairTimeLaw_isProb hM
  | islandStationary _ hM => exact islandStationaryPairTimeLaw_isProb hM
  | seedBankActive => exact seedBankActivePairTimeLaw_isProb
  | seedBankStationary => exact seedBankStationaryPairTimeLaw_isProb

def realFourLeafTreeObs : ObsChannel FourLeafCoalescentModel Bool where
  law := fourLeafTreeLaw

def realFourLeafTreeChannel : MeasureObsChannel FourLeafCoalescentModel Bool :=
  realFourLeafTreeObs.toMeasureChannel

def realPairClockBaseChannel : MeasureObsChannel FourLeafCoalescentModel ℝ where
  law := fourLeafPairTimeLaw
  isProb := fourLeafPairTimeLaw_isProb

def realFourLeafJointChannel : MeasureObsChannel FourLeafCoalescentModel (ℝ × Bool) :=
  realPairClockBaseChannel.prod realFourLeafTreeChannel

theorem realFourLeafJoint_refines_pairClock :
    MeasureRefines realFourLeafJointChannel realPairClockBaseChannel :=
  measureRefines_prod_left realPairClockBaseChannel realFourLeafTreeChannel

theorem realFourLeafJoint_refines_fourLeafTree :
    MeasureRefines realFourLeafJointChannel realFourLeafTreeChannel :=
  measureRefines_prod_right realPairClockBaseChannel realFourLeafTreeChannel

lemma fourLeafTreeLaw_exchangeable_eq (G : ExchangeableCoalescentGen)
    (hq4 : ∃ e : Pair4, 0 < G.q4 e) (hq3 : ∃ i j : Fin 3, i ≠ j ∧ 0 < G.q3 i j) :
    fourLeafTreeLaw (.exchangeable G hq4 hq3) = xiTreeShapeLaw := by
  apply law_ext
  intro b
  cases b <;>
    simp [fourLeafTreeLaw, xiTreeShapeLaw, bernoulliLaw,
      xiCoalescent_balanced_prob_eq_one_third G hq4 hq3]

lemma fourLeafTreeLaw_timeInhomExchangeable_eq (lam : ℝ → ℝ)
    (hprob : IsProbabilityMeasure (inhomPairTimeLaw lam))
    (G : ExchangeableCoalescentGen)
    (hq4 : ∃ e : Pair4, 0 < G.q4 e) (hq3 : ∃ i j : Fin 3, i ≠ j ∧ 0 < G.q3 i j) :
    fourLeafTreeLaw (.timeInhomExchangeable lam hprob G hq4 hq3) = xiTreeShapeLaw := by
  apply law_ext
  intro b
  cases b <;>
    simp [fourLeafTreeLaw, xiTreeShapeLaw, bernoulliLaw,
      xiCoalescent_balanced_prob_eq_one_third G hq4 hq3]

theorem realSplit4b_fourLeaf_ctmc_splits_exchangeable
    (G₁ G₂ : ExchangeableCoalescentGen)
    (hq4₁ : ∃ e : Pair4, 0 < G₁.q4 e) (hq3₁ : ∃ i j : Fin 3, i ≠ j ∧ 0 < G₁.q3 i j)
    (hq4₂ : ∃ e : Pair4, 0 < G₂.q4 e) (hq3₂ : ∃ i j : Fin 3, i ≠ j ∧ 0 < G₂.q3 i j)
    {M : ℝ} (hM : 0 < M) :
    let m₁ := FourLeafCoalescentModel.exchangeable G₁ hq4₁ hq3₁
    let m₂ := FourLeafCoalescentModel.exchangeable G₂ hq4₂ hq3₂
    let mIICR_isl := FourLeafCoalescentModel.timeInhomExchangeable
      (islandStationaryIicrHazard M)
      (inhomPairTimeLaw_islandStationaryIicr_isProb hM) G₁ hq4₁ hq3₁
    let mIICR_sb := FourLeafCoalescentModel.timeInhomExchangeable
      seedBankStationaryIicrHazard
      inhomPairTimeLaw_seedBankStationaryIicr_isProb G₁ hq4₁ hq3₁
    MeasureRefines realFourLeafJointChannel realPairClockBaseChannel ∧
    MeasureRefines realFourLeafJointChannel realFourLeafTreeChannel ∧
    MeasureObsEquiv realFourLeafTreeChannel m₁ m₂ ∧
    (realFourLeafTreeChannel.law m₁).real {true} = 1 / 3 ∧
    (∀ a : ℝ, 0 < a →
      realPairClockBaseChannel.law (.islandStationary M hM) ≠ FoldedCounts.exponential a) ∧
    (∀ a : ℝ, 0 < a →
      realPairClockBaseChannel.law .seedBankStationary ≠ FoldedCounts.exponential a) ∧
    MeasureObsEquiv realPairClockBaseChannel mIICR_isl (.islandStationary M hM) ∧
    MeasureObsEquiv realPairClockBaseChannel mIICR_sb .seedBankStationary ∧
    0 < tvMeasure (realFourLeafTreeChannel.law m₁)
      (realFourLeafTreeChannel.law (.islandOneDeme M hM)) ∧
    0 < tvMeasure (realFourLeafTreeChannel.law m₁)
      (realFourLeafTreeChannel.law (.islandStationary M hM)) ∧
    0 < tvMeasure (realFourLeafTreeChannel.law m₁)
      (realFourLeafTreeChannel.law .seedBankActive) ∧
    0 < tvMeasure (realFourLeafTreeChannel.law m₁)
      (realFourLeafTreeChannel.law .seedBankStationary) ∧
    0 < tvMeasure (realFourLeafJointChannel.law mIICR_isl)
      (realFourLeafJointChannel.law (.islandStationary M hM)) ∧
    0 < tvMeasure (realFourLeafJointChannel.law mIICR_sb)
      (realFourLeafJointChannel.law .seedBankStationary) ∧
    MeasureStrictRefines realFourLeafJointChannel realPairClockBaseChannel ∧
    MeasureSplitsFiber realFourLeafJointChannel
      (MeasureFiber realPairClockBaseChannel (.islandStationary M hM)) ∧
    MeasureSplitsFiber realFourLeafJointChannel
      (MeasureFiber realPairClockBaseChannel .seedBankStationary) := by
  intro m₁ m₂ mIICR_isl mIICR_sb
  have hex_eq : MeasureObsEquiv realFourLeafTreeChannel m₁ m₂ := by
    change lawToMeasure (fourLeafTreeLaw m₁) = lawToMeasure (fourLeafTreeLaw m₂)
    rw [fourLeafTreeLaw_exchangeable_eq, fourLeafTreeLaw_exchangeable_eq]
  have hm1_real : (realFourLeafTreeChannel.law m₁).real {true} = 1 / 3 := by
    change (lawToMeasure (fourLeafTreeLaw m₁)).real {true} = 1 / 3
    rw [lawToMeasure_real_singleton, fourLeafTreeLaw_exchangeable_eq]
    rfl
  have hiicr_isl_eq :
      MeasureObsEquiv realPairClockBaseChannel mIICR_isl (.islandStationary M hM) :=
    inhomPairTimeLaw_islandStationaryIicr_eq hM
  have hiicr_sb_eq :
      MeasureObsEquiv realPairClockBaseChannel mIICR_sb .seedBankStationary :=
    inhomPairTimeLaw_seedBankStationaryIicr_eq
  have hisl_props := islandCTMC_hittingProb_properties hM
    (islandHittingProb_harmonic hM) rfl rfl
  have hsb_props := seedBankCTMC_hittingProb_properties
    seedBankHittingProb_harmonic rfl rfl
  have hne_i1 : realFourLeafTreeChannel.law m₁ ≠
      realFourLeafTreeChannel.law (.islandOneDeme M hM) := by
    intro h
    have hlaw : fourLeafTreeLaw m₁ = fourLeafTreeLaw (.islandOneDeme M hM) :=
      lawToMeasure_injective h
    have ht := congrArg (fun L : Law Bool => L.mass true) hlaw
    rw [fourLeafTreeLaw_exchangeable_eq] at ht
    change (1 / 3 : ℝ) = islandHittingProb M .s4_40 at ht
    linarith [hisl_props.2.1.2]
  have hne_is : realFourLeafTreeChannel.law m₁ ≠
      realFourLeafTreeChannel.law (.islandStationary M hM) := by
    intro h
    have hlaw : fourLeafTreeLaw m₁ = fourLeafTreeLaw (.islandStationary M hM) :=
      lawToMeasure_injective h
    have ht := congrArg (fun L : Law Bool => L.mass true) hlaw
    rw [fourLeafTreeLaw_exchangeable_eq] at ht
    change (1 / 3 : ℝ) = islandStationaryBalancedProb M at ht
    unfold islandStationaryBalancedProb at ht
    linarith [hisl_props.2.2.1, hisl_props.2.2.2]
  have hne_sa : realFourLeafTreeChannel.law m₁ ≠
      realFourLeafTreeChannel.law .seedBankActive := by
    intro h
    have hlaw : fourLeafTreeLaw m₁ = fourLeafTreeLaw .seedBankActive :=
      lawToMeasure_injective h
    have ht := congrArg (fun L : Law Bool => L.mass true) hlaw
    rw [fourLeafTreeLaw_exchangeable_eq] at ht
    change (1 / 3 : ℝ) = seedBankHittingProb .x4 at ht
    exact hsb_props.2.1.2 ht.symm
  have hne_ss : realFourLeafTreeChannel.law m₁ ≠
      realFourLeafTreeChannel.law .seedBankStationary := by
    intro h
    have hlaw : fourLeafTreeLaw m₁ = fourLeafTreeLaw .seedBankStationary :=
      lawToMeasure_injective h
    have ht := congrArg (fun L : Law Bool => L.mass true) hlaw
    rw [fourLeafTreeLaw_exchangeable_eq] at ht
    change (1 / 3 : ℝ) = 49 / 184 at ht
    norm_num at ht
  have htree_iicr_isl : realFourLeafTreeChannel.law mIICR_isl = realFourLeafTreeChannel.law m₁ := by
    change lawToMeasure (fourLeafTreeLaw mIICR_isl) = lawToMeasure (fourLeafTreeLaw m₁)
    rw [fourLeafTreeLaw_timeInhomExchangeable_eq, fourLeafTreeLaw_exchangeable_eq]
  have htree_iicr_sb : realFourLeafTreeChannel.law mIICR_sb = realFourLeafTreeChannel.law m₁ := by
    change lawToMeasure (fourLeafTreeLaw mIICR_sb) = lawToMeasure (fourLeafTreeLaw m₁)
    rw [fourLeafTreeLaw_timeInhomExchangeable_eq, fourLeafTreeLaw_exchangeable_eq]
  have hne_joint_isl : realFourLeafJointChannel.law mIICR_isl ≠
      realFourLeafJointChannel.law (.islandStationary M hM) := by
    intro h
    have htree : realFourLeafTreeChannel.law mIICR_isl =
        realFourLeafTreeChannel.law (.islandStationary M hM) :=
      measureRefines_obsEquiv realFourLeafJoint_refines_fourLeafTree h
    rw [htree_iicr_isl] at htree
    exact hne_is htree
  have hne_joint_sb : realFourLeafJointChannel.law mIICR_sb ≠
      realFourLeafJointChannel.law .seedBankStationary := by
    intro h
    have htree : realFourLeafTreeChannel.law mIICR_sb =
        realFourLeafTreeChannel.law .seedBankStationary :=
      measureRefines_obsEquiv realFourLeafJoint_refines_fourLeafTree h
    rw [htree_iicr_sb] at htree
    exact hne_ss htree
  have hsplit_isl : MeasureSplitsFiber realFourLeafJointChannel
      (MeasureFiber realPairClockBaseChannel (.islandStationary M hM)) :=
    ⟨mIICR_isl, hiicr_isl_eq, .islandStationary M hM, rfl, hne_joint_isl⟩
  have hsplit_sb : MeasureSplitsFiber realFourLeafJointChannel
      (MeasureFiber realPairClockBaseChannel .seedBankStationary) :=
    ⟨mIICR_sb, hiicr_sb_eq, .seedBankStationary, rfl, hne_joint_sb⟩
  have hstrict : MeasureStrictRefines realFourLeafJointChannel realPairClockBaseChannel :=
    measure_strictRefinement_of_splits_base_fiber realFourLeafJoint_refines_pairClock
      (fun _ hm1 _ hm2 => hm1.trans hm2.symm) hsplit_isl
  exact ⟨realFourLeafJoint_refines_pairClock, realFourLeafJoint_refines_fourLeafTree,
    hex_eq, hm1_real,
    islandStationaryPairTimeLaw_ne_exponential hM,
    seedBankStationaryPairTimeLaw_ne_exponential,
    hiicr_isl_eq, hiicr_sb_eq,
    tvMeasure_pos_of_ne hne_i1, tvMeasure_pos_of_ne hne_is,
    tvMeasure_pos_of_ne hne_sa, tvMeasure_pos_of_ne hne_ss,
    tvMeasure_pos_of_ne hne_joint_isl, tvMeasure_pos_of_ne hne_joint_sb,
    hstrict, hsplit_isl, hsplit_sb⟩

def fourSfsCandidateLibrary :
    MeasureCandidateLibrary FourSfsModel (Fin 2) (Fin 2) realFourSfsFoldedChannel where
  Space := fun i => match i with | 0 => Fin 2 | 1 => Fin 3
  measSpace := fun i => match i with
    | 0 => inferInstance
    | 1 => inferInstance
  channel := fun i => match i with
    | 0 => realFourSfsFoldedChannel
    | 1 => realFourSfsUnfoldedChannel
  refines := fun i => by
    fin_cases i
    · exact measureRefines_refl realFourSfsFoldedChannel
    · exact realFourSfsUnfolded_refines_folded
  cost := fun i => match i with | 0 => 1 | 1 => 2
  cost_nonneg := fun i => by fin_cases i <;> norm_num

def wfCandidateLibrary (K N0 n1 n2 : ℕ) :
    MeasureCandidateLibrary (WFModelParam K N0) (Fin (n1 + 1)) (Fin 2)
      (realWFSingleTimeChannel K N0 n1) where
  Space := fun i => match i with | 0 => Fin (n1 + 1) | 1 => Fin (n1 + 1) × Fin (n2 + 1)
  measSpace := fun i => match i with
    | 0 => inferInstance
    | 1 => inferInstance
  channel := fun i => match i with
    | 0 => realWFSingleTimeChannel K N0 n1
    | 1 => realWFTwoTimeChannel K N0 n1 n2
  refines := fun i => by
    fin_cases i
    · exact measureRefines_refl _
    · exact realWFTwoTime_refines_singleTime K N0 n1 n2
  cost := fun i => match i with | 0 => 1 | 1 => 3
  cost_nonneg := fun i => by fin_cases i <;> norm_num

def pairSurvivalCandidateLibrary :
    MeasureCandidateLibrary KilledPairKernel (Fin 2 × Bool) (Fin 3)
      realPairOneDateChannel where
  Space := fun i => match i with
    | 0 => Fin 2 × Bool
    | 1 => Fin 2 × Fin 3
    | 2 => Fin 2 × Option (Fin 2)
  measSpace := fun i => match i with
    | 0 => inferInstance
    | 1 => inferInstance
    | 2 => inferInstance
  channel := fun i => match i with
    | 0 => realPairOneDateChannel
    | 1 => realPairTwoDateChannel
    | 2 => realPairNextStateChannel
  refines := fun i => by
    fin_cases i
    · exact measureRefines_refl _
    · exact realPairTwoDate_refines_oneDate
    · exact realPairNextState_refines_oneDate
  cost := fun i => match i with | 0 => 1 | 1 => 2 | 2 => 5
  cost_nonneg := fun i => by fin_cases i <;> norm_num

theorem real_nextMeasurementOracle_optimality {K N0 n1 n2 : ℕ}
    (hK : 1 ≤ K) (hn1 : 2 ≤ n1) (hn2 : 1 ≤ n2)
    (mNeut mSel : WFModelParam K N0)
    (hμ : mNeut.μ0 = mSel.μ0) (hneut : mNeut.s = 0) (hsel : 0 < mSel.s)
    (hsupp : ∃ k0 : Fin (N0 + 1), 0 < mSel.μ0.mass k0 ∧ 0 < (k0 : ℕ) ∧ (k0 : ℕ) < N0) :
    (∃ m0 : FourSfsModel,
      ∃ iStar : Fin 2, iStar = 1 ∧
        MeasureStrictRefines (fourSfsCandidateLibrary.channel iStar) realFourSfsFoldedChannel ∧
        MeasureSplitsFiber (fourSfsCandidateLibrary.channel iStar)
          (MeasureFiber realFourSfsFoldedChannel m0) ∧
        ∀ j : Fin 2, MeasureSplitsFiber (fourSfsCandidateLibrary.channel j)
          (MeasureFiber realFourSfsFoldedChannel m0) →
          fourSfsCandidateLibrary.cost iStar ≤ fourSfsCandidateLibrary.cost j) ∧
    (∃ iStar : Fin 2, iStar = 1 ∧
      MeasureStrictRefines ((wfCandidateLibrary K N0 n1 n2).channel iStar)
        (realWFSingleTimeChannel K N0 n1) ∧
      MeasureSplitsFiber ((wfCandidateLibrary K N0 n1 n2).channel iStar)
        (MeasureFiber (realWFSingleTimeChannel K N0 n1) mNeut) ∧
      ∀ j : Fin 2, MeasureSplitsFiber ((wfCandidateLibrary K N0 n1 n2).channel j)
        (MeasureFiber (realWFSingleTimeChannel K N0 n1) mNeut) →
        (wfCandidateLibrary K N0 n1 n2).cost iStar ≤ (wfCandidateLibrary K N0 n1 n2).cost j) ∧
    (∃ iStar : Fin 3, iStar = 1 ∧
      MeasureStrictRefines (pairSurvivalCandidateLibrary.channel iStar) realPairOneDateChannel ∧
      MeasureSplitsFiber (pairSurvivalCandidateLibrary.channel iStar)
        (MeasureFiber realPairOneDateChannel kInhom1) ∧
      ∀ j : Fin 3, MeasureSplitsFiber (pairSurvivalCandidateLibrary.channel j)
        (MeasureFiber realPairOneDateChannel kInhom1) →
        pairSurvivalCandidateLibrary.cost iStar ≤ pairSurvivalCandidateLibrary.cost j) ∧
    (∃ iStar : Fin 3, iStar = 2 ∧
      MeasureStrictRefines (pairSurvivalCandidateLibrary.channel iStar) realPairOneDateChannel ∧
      MeasureSplitsFiber (pairSurvivalCandidateLibrary.channel iStar)
        ({kDiagHalf, kUnifHalf} : Set KilledPairKernel) ∧
      ∀ j : Fin 3, MeasureSplitsFiber (pairSurvivalCandidateLibrary.channel j)
        ({kDiagHalf, kUnifHalf} : Set KilledPairKernel) →
        pairSurvivalCandidateLibrary.cost iStar ≤ pairSurvivalCandidateLibrary.cost j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨_, c, _, _, hcross⟩ := realSplit1_fourSfs_folded_to_unfolded
    obtain ⟨m0, _, _, _, _, hsplit⟩ := hcross c le_rfl
    obtain ⟨iStar, hstrict, hsp, hmin⟩ :=
      measureNextMeasurementOracle_splits_base_fiber fourSfsCandidateLibrary m0 ⟨1, hsplit⟩
    have hiStar : iStar = 1 := by
      fin_cases iStar
      · exfalso
        exact measure_no_garbling_splits_base_fiber realFourSfsFoldedChannel
          realFourSfsFoldedChannel (measureRefines_refl _) m0 hsp
      · rfl
    exact ⟨m0, iStar, hiStar, hstrict, hsp, hmin⟩
  · have hwf := (realSplit3_wf_singleTime_to_twoTime hK hn1 hn2 mNeut mSel hμ hneut hsel hsupp)
    obtain ⟨iStar, hstrict, hsp, hmin⟩ :=
      measureNextMeasurementOracle_splits_base_fiber (wfCandidateLibrary K N0 n1 n2) mNeut
        ⟨1, hwf.2.2.2.2.2⟩
    have hiStar : iStar = 1 := by
      fin_cases iStar
      · exfalso
        exact measure_no_garbling_splits_base_fiber (realWFSingleTimeChannel K N0 n1)
          (realWFSingleTimeChannel K N0 n1) (measureRefines_refl _) mNeut hsp
      · rfl
    exact ⟨iStar, hiStar, hstrict, hsp, hmin⟩
  · have hsplit1 : MeasureSplitsFiber (pairSurvivalCandidateLibrary.channel 1)
        (MeasureFiber realPairOneDateChannel kInhom1) :=
      ⟨kInhom1, rfl, kInhom2, kInhom_oneDate_equiv.symm, kInhom_twoDate_ne⟩
    obtain ⟨iStar, hstrict, hsp, hmin⟩ :=
      measureNextMeasurementOracle_splits_base_fiber pairSurvivalCandidateLibrary kInhom1
        ⟨1, hsplit1⟩
    have hiStar : iStar = 1 := by
      fin_cases iStar
      · exfalso
        exact measure_no_garbling_splits_base_fiber realPairOneDateChannel
          realPairOneDateChannel (measureRefines_refl _) kInhom1 hsp
      · rfl
      · have hle := hmin 1 hsplit1
        dsimp [pairSurvivalCandidateLibrary] at hle
        norm_num at hle
    exact ⟨iStar, hiStar, hstrict, hsp, hmin⟩
  · have hconst : ∀ m₁ ∈ ({kDiagHalf, kUnifHalf} : Set KilledPairKernel),
        ∀ m₂ ∈ ({kDiagHalf, kUnifHalf} : Set KilledPairKernel),
        realPairOneDateChannel.law m₁ = realPairOneDateChannel.law m₂ := by
      intro m₁ hm₁ m₂ hm₂
      rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
      · rfl
      · exact kHalf_oneDate_equiv
      · exact kHalf_oneDate_equiv.symm
      · rfl
    have hsplit2 : MeasureSplitsFiber (pairSurvivalCandidateLibrary.channel 2)
        ({kDiagHalf, kUnifHalf} : Set KilledPairKernel) :=
      ⟨kDiagHalf, Or.inl rfl, kUnifHalf, Or.inr rfl, kHalf_nextState_ne⟩
    obtain ⟨iStar, hstrict, hsp, hmin⟩ :=
      measureNextMeasurementOracle_splits_fiber pairSurvivalCandidateLibrary
        ({kDiagHalf, kUnifHalf} : Set KilledPairKernel) hconst ⟨2, hsplit2⟩
    have hiStar : iStar = 2 := by
      fin_cases iStar
      · exfalso
        rcases hsp with ⟨m₁, hm₁, m₂, hm₂, hne⟩
        exact hne (hconst m₁ hm₁ m₂ hm₂)
      · exfalso
        rcases hsp with ⟨m₁, hm₁, m₂, hm₂, hne⟩
        rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
        · exact hne rfl
        · exact hne kHalf_twoDate_equiv
        · exact hne kHalf_twoDate_equiv.symm
        · exact hne rfl
      · rfl
    exact ⟨iStar, hiStar, hstrict, hsp, hmin⟩

end Rhone.Statistics.ObservationChannel.MeasurementDesign
