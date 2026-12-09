/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.SegregatingSfsAbsorption
public import Rhone.Coalescent.Lambda.ExcursionLambdaAbsorption
public import Rhone.Coalescent.TwoTypeAncestry.PairMergerTimeLaw

/-! # The full segregating mutation spectrum of the stationary two-type model -/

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

noncomputable def twoTypeStationarySfsSource (N : ℕ) : ProbabilityMeasure (ℕ → Parts) :=
  ⟨P N, twoTypeStationaryPhysicalPartitionLaw_probability w ρ ε hw hρ hε u hu₀ husum hu N⟩

local notation "μ" => twoTypeStationarySfsSource (α := α) w ρ ε hw hρ hε u hu₀ husum hu

omit [SecondCountableTopology Parts] [BorelSpace Parts]
  [∀ m : ℕ, MeasurableSpace (D (sfsHorizon m) Parts)]
  [∀ m : ℕ, BorelSpace (D (sfsHorizon m) Parts)] in
noncomputable def twoTypeStationarySfsHistory (ε : ℕ → ℝ) (N m : ℕ) :
    (ℕ → Parts) → D (sfsHorizon m) Parts :=
  integerGridPath ((N : ℝ) * ε N) (sfsHorizon_pos m)

noncomputable def twoTypeStationaryUntruncatedSfsLaw (θ : ℝ≥0) (N : ℕ) :
    ProbabilityMeasure (SegregatingBins α → ℕ) :=
  terminalSegregatingSfsLaw θ (μ N) (twoTypeStationarySfsHistory ε N)

noncomputable def excursionSfsSource (η : ℝ≥0) {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r) :
    ProbabilityMeasure ((ℕ → Parts) × (ℕ → ℝ)) :=
  ⟨(lambdaPartitionChain α (excursionLambda η (founderCaptureLaw φ r hφ hr))).jumpHoldLaw ⊥,
    inferInstance⟩

noncomputable def excursionSfsHistory (η : ℝ≥0) {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (m : ℕ) :
    ((ℕ → Parts) × (ℕ → ℝ)) → D (sfsHorizon m) Parts :=
  (lambdaPartitionChain α (excursionLambda η (founderCaptureLaw φ r hφ hr)))
    |>.uncappedJumpHoldPath (sfsHorizon_pos m) id

noncomputable def excursionUntruncatedSfsLaw (θ η : ℝ≥0) {φ r : ℝ}
    (hφ : 0 < φ) (hr : 0 ≤ r) : ProbabilityMeasure (SegregatingBins α → ℕ) :=
  terminalSegregatingSfsLaw θ (excursionSfsSource η hφ hr) (excursionSfsHistory η hφ hr)

omit [SecondCountableTopology (Finpartition (univ : Finset α))]
  [BorelSpace (Finpartition (univ : Finset α))]
  [∀ m : ℕ, MeasurableSpace (D (sfsHorizon m) (Finpartition (univ : Finset α)))]
  [∀ m : ℕ, BorelSpace (D (sfsHorizon m) (Finpartition (univ : Finset α)))] in
theorem ae_twoTypeStationarySfsHistory_coherent (N : ℕ) (hc : 0 < (N : ℝ) * ε N) :
    ∀ᵐ p ∂(μ N).toMeasure, CoherentCoarsening (twoTypeStationarySfsHistory ε N) p := by
  filter_upwards [ae_twoTypeStationaryPhysicalPartitionLaw_monotone (α := α)
    w ρ ε hw hρ hε u hu₀ husum hu N] with p hp
  constructor
  · intro m s t hst
    change integerGridPath _ _ p s ≤ integerGridPath _ _ p t
    rw [integerGridPath_apply hc, integerGridPath_apply hc]
    exact hp (Nat.floor_le_floor (div_le_div_of_nonneg_right hst hc.le))
  · intro m n s t hst
    exact integerGridPath_apply_eq_on_overlap hc (sfsHorizon_pos m) (sfsHorizon_pos n) p s t hst

theorem ae_excursionSfsHistory_coherent (η : ℝ≥0) {φ r : ℝ}
    (hφ : 0 < φ) (hr : 0 ≤ r) :
    ∀ᵐ p ∂(excursionSfsSource (α := α) η hφ hr).toMeasure,
      CoherentCoarsening (excursionSfsHistory η hφ hr) p := by
  let R := lambdaPartitionChain α (excursionLambda η (founderCaptureLaw φ r hφ hr))
  have ho := R.ae_uncappedJumpHoldPath_apply_eq_on_overlap ⊥ (id : Parts → Parts)
  have hm (m : ℕ) : ∀ᵐ p ∂R.jumpHoldLaw ⊥,
      Monotone (fun t : Set.Icc (0 : ℝ) (sfsHorizon m) => excursionSfsHistory η hφ hr m p t) := by
    have h := R.ae_pathProbabilityMeasure_monotone ⊥ (sfsHorizon_pos m)
      (lambdaPartitionQ_eq_zero_of_not_le _)
    exact (ae_map_iff (R.measurable_uncappedJumpHoldPath (sfsHorizon_pos m) id).aemeasurable
      (measurableSet_skorokhod_monotone (sfsHorizon_pos m).le)).mp h
  filter_upwards [ho, ae_all_iff.mpr hm] with p hp hm
  exact ⟨hm, fun m n s t h => hp (sfsHorizon_pos m) (sfsHorizon_pos n) s t h⟩

theorem eventually_uniform_event_twoTypeStationaryUntruncatedSfsLaw
    {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (η : ℝ≥0) (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * ((N : ℝ) * ε N)))
      atTop (𝓝 (η : ℝ))) (θ : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ A : Set (SegregatingBins α → ℕ),
      |(twoTypeStationaryUntruncatedSfsLaw w ρ ε hw hρ hε u hu₀ husum hu θ N).toMeasure.real A -
        (excursionUntruncatedSfsLaw θ η hφ hr).toMeasure.real A| < δ := by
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
  refine eventually_uniform_event_of_truncation _ _
    (fun m N => finitePoissonCountMixture θ (A m N))
    (fun m => finitePoissonCountMixture θ (B m)) ?_ ?_ hδ
  · intro m e he
    apply eventually_uniform_event_finitePoissonCountMixture θ _ he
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
      have ht : (n : ℝ) ≤ (sfsEndpoint n : ℝ) := by
        change (n : ℝ) ≤ (n : ℝ) + 1
        exact le_add_of_nonneg_right zero_le_one
      exact hne (hL (sfsHorizon_pos n) (sfsEndpoint n)
        (hm.trans ((Nat.cast_le.mpr hn).trans ht)))
    obtain ⟨m, hm⟩ := (hlim.eventually_lt_const he).exists
    refine ⟨m, fun E => (abs_terminalSegregatingSfsLaw_sub_le θ ν b hb
      (ae_excursionSfsHistory_coherent η hφ hr) m E).trans_lt hm, ?_⟩
    let good : Set (D (sfsHorizon m) Parts) := {p | p (sfsEndpoint m) = ⊤}
    have hg : MeasurableSet good :=
      measurable_skorokhod_eval_finite _ (measurableSet_singleton _)
    have hN (N : ℕ) : (μ N).toMeasure.real (sfsNotAbsorbed (a N) m) =
        1 - (twoTypeStationaryGridProbability (α := α) w ρ ε hw hρ hε u hu₀ husum hu
          (sfsHorizon_pos m) N).toMeasure.real good := by
      change (P N).real ((a N m) ⁻¹' good)ᶜ = 1 - (Measure.map (a N m) (P N)).real good
      let : IsProbabilityMeasure (P N) := (μ N).property
      rw [map_measureReal_apply (ha N m) hg, measureReal_compl (ha N m hg)]
      simp [measureReal_def]
    have hν : ν.toMeasure.real (sfsNotAbsorbed b m) =
        1 - (R.pathProbabilityMeasure ⊥ (sfsHorizon_pos m)).toMeasure.real good := by
      change ν.toMeasure.real (b m ⁻¹' good)ᶜ = 1 - (Measure.map (b m) ν.toMeasure).real good
      rw [map_measureReal_apply (hb m) hg, measureReal_compl (hb m hg)]
      simp [measureReal_def]
    have hF := tendsto_twoTypeStationaryGridProbability_real_cylinder (α := α) w ρ ε hw hρ hε
      u hu₀ hu husum hφ hr hwlim hρlim hc hεpos η hη (sfsHorizon_pos m)
      (m := 1) (fun _ => sfsEndpoint m) (monotone_const) (fun _ => ⊤)
    have heq : {p : D (sfsHorizon m) Parts | ∀ _ : Fin 1, p (sfsEndpoint m) = ⊤} = good := by
      ext p
      exact ⟨fun h => h 0, fun h _ => h⟩
    simp only [heq] at hF
    have hclose : Tendsto (fun N => (μ N).toMeasure.real (sfsNotAbsorbed (a N) m))
        atTop (𝓝 (ν.toMeasure.real (sfsNotAbsorbed b m))) := by
      simp only [hN, hν]
      exact tendsto_const_nhds.sub hF
    filter_upwards [hclose.eventually_lt_const hm, hεpos, eventually_ge_atTop 1] with N hnear heN hN
    have hclock : 0 < (N : ℝ) * ε N := mul_pos (by exact_mod_cast (show 0 < N by omega)) heN
    intro E
    exact (abs_terminalSegregatingSfsLaw_sub_le θ (μ N) (a N) (ha N)
      (ae_twoTypeStationarySfsHistory_coherent w ρ ε hw hρ hε u hu₀ husum hu N hclock)
      m E).trans_lt hnear

end Rhone.Coalescent
