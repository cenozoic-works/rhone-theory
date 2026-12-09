/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.StationaryUniformAbsorption
public import Rhone.Coalescent.TwoTypeAncestry.StationaryUntruncatedSfs
public import Rhone.Probability.WeakConvergence.WeakLawTruncation

/-! # The untruncated segregating branch-length vectors -/

@[expose] public section

namespace Rhone.Coalescent

open Filter Finset Matrix MeasureTheory ProbabilityTheory Rhone.MarkovChain
open Rhone.Probability TwoTypeLineageState
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped Topology NNReal

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

variable [MetricSpace (Finpartition (univ : Finset α))]
  [SecondCountableTopology (Finpartition (univ : Finset α))]
  [BorelSpace (Finpartition (univ : Finset α))]
  [∀ m : ℕ, MeasurableSpace (D (sfsHorizon m) (Finpartition (univ : Finset α)))]
  [∀ m : ℕ, BorelSpace (D (sfsHorizon m) (Finpartition (univ : Finset α)))]

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
  (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i)
  (husum : ∀ N, ∑ i, u N i = 1)
  (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)

local notation "P" =>
  twoTypeStationaryPhysicalPartitionLaw (α := α) w ρ ε hw hρ hε u hu₀ husum hu

local notation "μ" => twoTypeStationarySfsSource (α := α) w ρ ε hw hρ hε u hu₀ husum hu

noncomputable def twoTypeStationaryUntruncatedLengthLaw (N : ℕ) :
    ProbabilityMeasure (SegregatingBins α → ℝ) :=
  (μ N).map (terminalSegregatingLengths (twoTypeStationarySfsHistory ε N))

noncomputable def excursionUntruncatedLengthLaw (η : ℝ≥0) {φ r : ℝ}
    (hφ : 0 < φ) (hr : 0 ≤ r) : ProbabilityMeasure (SegregatingBins α → ℝ) :=
  (excursionSfsSource η hφ hr).map (terminalSegregatingLengths (excursionSfsHistory η hφ hr))

omit [SecondCountableTopology (Finpartition (univ : Finset α))]
  [BorelSpace (Finpartition (univ : Finset α))]
  [∀ m : ℕ, MeasurableSpace (D (sfsHorizon m) (Finpartition (univ : Finset α)))]
  [∀ m : ℕ, BorelSpace (D (sfsHorizon m) (Finpartition (univ : Finset α)))] in
theorem eventually_twoTypeStationarySfsHistory_notAbsorbed_le_exp
    {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N) :
    ∃ D > 0, ∃ a > 0, ∀ᶠ N : ℕ in atTop,
      0 < (N : ℝ) * ε N ∧ ∀ m : ℕ,
        (μ N).toMeasure.real (sfsNotAbsorbed (twoTypeStationarySfsHistory ε N) m) ≤
          D * Real.exp (-(a * sfsHorizon m)) := by
  obtain ⟨D, hD, a, ha, H⟩ := eventually_twoTypeStationaryPhysicalPartitionLaw_survival_le_exp
    (α := α) w ρ ε hw hρ hε u hu₀ husum hu hφ hr hwlim hρlim hc hεpos
  refine ⟨D, hD, a, ha, ?_⟩
  filter_upwards [H, hεpos, eventually_ge_atTop 1] with N hN he hn
  have hclock : 0 < (N : ℝ) * ε N := mul_pos (by exact_mod_cast (show 0 < N by omega)) he
  refine ⟨hclock, fun m => ?_⟩
  have heq : sfsNotAbsorbed (twoTypeStationarySfsHistory (α := α) ε N) m =
      {p : ℕ → Parts | p ⌊sfsHorizon m / ((N : ℝ) * ε N)⌋₊ ≠ ⊤} := by
    ext p
    change (integerGridPath _ (sfsHorizon_pos m) p (sfsEndpoint m) ≠ ⊤) ↔ _
    rw [integerGridPath_apply hclock]
    rfl
  rw [heq]
  exact hN _ (sfsHorizon_pos m).le

theorem tendsto_twoTypeStationaryUntruncatedLengthLaw
    {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (η : ℝ≥0) (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * ((N : ℝ) * ε N)))
      atTop (𝓝 (η : ℝ))) :
    Tendsto (twoTypeStationaryUntruncatedLengthLaw (α := α) w ρ ε hw hρ hε u hu₀ husum hu)
      atTop (𝓝 (excursionUntruncatedLengthLaw η hφ hr)) := by
  let a := twoTypeStationarySfsHistory (α := α) ε
  let b := excursionSfsHistory (α := α) η hφ hr
  let ν := excursionSfsSource (α := α) η hφ hr
  let R := lambdaPartitionChain α (excursionLambda η (founderCaptureLaw φ r hφ hr))
  have ha (N m : ℕ) : Measurable (a N m) := measurable_integerGridPath _ _
  have hb (m : ℕ) : Measurable (b m) := R.measurable_uncappedJumpHoldPath (sfsHorizon_pos m) id
  let A (m N : ℕ) := (μ N).map (fun p => truncatedSegregatingLengths (a N m p))
  let B (m : ℕ) := ν.map (fun p => truncatedSegregatingLengths (b m p))
  have haMap (m N : ℕ) : A m N =
      (twoTypeStationaryGridProbability w ρ ε hw hρ hε u hu₀ husum hu
        (sfsHorizon_pos m) N).map truncatedSegregatingLengths := by
    apply Subtype.ext
    change Measure.map _ (P N) = Measure.map _ (Measure.map (a N m) (P N))
    rw [Measure.map_map (measurable_truncatedSegregatingLengths (sfsHorizon_pos m).le) (ha N m)]
    rfl
  have hbMap (m : ℕ) : B m =
      (R.pathProbabilityMeasure ⊥ (sfsHorizon_pos m)).map truncatedSegregatingLengths := by
    apply Subtype.ext
    change Measure.map _ ν.toMeasure = Measure.map _ (Measure.map (b m) ν.toMeasure)
    rw [Measure.map_map (measurable_truncatedSegregatingLengths (sfsHorizon_pos m).le) (hb m)]
    rfl
  refine tendsto_probabilityMeasure_of_uniform_truncation A B ?_ ?_
  · intro m
    have hmap : A m = fun N => (twoTypeStationaryGridProbability (α := α) w ρ ε hw hρ hε
        u hu₀ husum hu (sfsHorizon_pos m) N).map truncatedSegregatingLengths :=
      funext (haMap m)
    rw [hmap, hbMap]
    exact tendsto_twoTypeStationary_truncatedSegregatingLengths (α := α)
      w ρ ε hw hρ hε u hu₀ hu husum hφ hr hwlim hρlim hc hεpos η hη (sfsHorizon_pos m)
  · intro e he
    have hlim : Tendsto (fun m => ν.toMeasure.real (sfsNotAbsorbed b m)) atTop (𝓝 0) := by
      apply tendsto_measureReal_of_ae_eventually_notMem ν _ (measurableSet_sfsNotAbsorbed b hb)
      filter_upwards [ae_excursionLambda_founder_uncappedJumpHoldPath_eq_top (α := α)
        η hφ hr (⊥ : Parts)] with p hp
      obtain ⟨L, hL⟩ := hp
      obtain ⟨m, hm⟩ := exists_nat_ge L
      apply eventually_atTop.mpr
      refine ⟨m, fun n hn hne => ?_⟩
      have ht : (n : ℝ) ≤ (sfsEndpoint n : ℝ) := le_add_of_nonneg_right zero_le_one
      exact hne (hL (sfsHorizon_pos n) (sfsEndpoint n)
        (hm.trans ((Nat.cast_le.mpr hn).trans ht)))
    obtain ⟨D, hD, s, hs, hsN⟩ := eventually_twoTypeStationarySfsHistory_notAbsorbed_le_exp (α := α)
      w ρ ε hw hρ hε u hu₀ husum hu hφ hr hwlim hρlim hc hεpos
    have hf : Tendsto (fun m => sfsHorizon m) atTop atTop :=
      tendsto_atTop_mono (fun m => show (m : ℝ) ≤ sfsHorizon m from
        le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have he₀ : Tendsto (fun m => D * Real.exp (-(s * sfsHorizon m))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hf.const_mul_atTop hs)).const_mul D
    obtain ⟨m, hm, hm'⟩ := ((hlim.eventually_le_const he).and (he₀.eventually_le_const he)).exists
    refine ⟨m, ?_, ?_⟩
    · intro F hF
      exact (abs_probabilityMeasure_map_real_sub_le ν (measurable_terminalSegregatingLengths b hb)
        ((measurable_truncatedSegregatingLengths (sfsHorizon_pos m).le).comp (hb m))
        ((ae_excursionSfsHistory_coherent (α := α) η hφ hr).mono fun p hp hpa =>
          terminalSegregatingLengths_eq_of_absorbed b p m hp hpa) hF.measurableSet).trans hm
    · filter_upwards [hsN] with N hN
      intro F hF
      exact (abs_probabilityMeasure_map_real_sub_le (μ N)
        (measurable_terminalSegregatingLengths (a N) (ha N))
        ((measurable_truncatedSegregatingLengths (sfsHorizon_pos m).le).comp (ha N m))
        ((ae_twoTypeStationarySfsHistory_coherent (α := α) w ρ ε hw hρ hε u hu₀ husum hu N
          hN.1).mono fun p hp hpa =>
          terminalSegregatingLengths_eq_of_absorbed (a N) p m hp hpa) hF.measurableSet).trans
        ((hN.2 m).trans hm')

end Rhone.Coalescent
