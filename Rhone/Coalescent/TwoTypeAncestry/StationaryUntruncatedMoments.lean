/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.StationaryUntruncatedLengths
public import Rhone.Coalescent.ARG.SegregatingLengthMomentBound
public import Rhone.Probability.FiniteLaws.FinitePoissonMixtureExponentialMoment
public import Rhone.Probability.WeakConvergence.WeakMomentConvergence

/-! # Mixed moments of the full segregating branch lengths and counts -/

@[expose] public section

namespace Rhone.Coalescent

open Filter Finset Matrix MeasureTheory ProbabilityTheory Rhone.MarkovChain
open Rhone.Probability TwoTypeLineageState Topology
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

local notation "PopSource" => twoTypeStationarySfsSource (α := α) w ρ ε hw hρ hε u hu₀ husum hu

local notation "L" => twoTypeStationaryUntruncatedLengthLaw (α := α) w ρ ε hw hρ hε u hu₀ husum hu
local notation "S" θ =>
  twoTypeStationaryUntruncatedSfsLaw (α := α) w ρ ε hw hρ hε u hu₀ husum hu θ

omit [SecondCountableTopology (Finpartition (univ : Finset α))] in
theorem eventually_twoTypeStationaryUntruncatedLengthLaw_exp_bound
    {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N) :
    ∃ s > 0, ∃ C : ℝ, ∀ᶠ N in atTop,
      Integrable (fun x => Real.exp (s * ∑ i, max (x i) 0)) (L N).toMeasure ∧
      (∫ x, Real.exp (s * ∑ i, max (x i) 0) ∂(L N).toMeasure) ≤ C := by
  obtain ⟨D, hD, a, ha, htail⟩ := eventually_twoTypeStationarySfsHistory_notAbsorbed_le_exp
    (α := α) w ρ ε hw hρ hε u hu₀ husum hu hφ hr hwlim hρlim hc hεpos
  let b := (Fintype.card (SegregatingBins α) : ℝ) * Fintype.card α + 1
  let s := a / b / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  refine ⟨s, hs, 1 + (D + 1) * Real.exp a * s / (a / b - s), ?_⟩
  filter_upwards [htail] with N hN
  exact terminalSegregatingLengthLaw_exponential_bound (PopSource N)
    (twoTypeStationarySfsHistory ε N)
    (fun _ => measurable_integerGridPath _ _)
    (ae_twoTypeStationarySfsHistory_coherent (α := α) w ρ ε hw hρ hε u hu₀ husum hu N hN.1)
    hD ha hN.2 hs (by change s < a / b; linarith [show s = a / b / 2 from rfl])

omit [SecondCountableTopology (Finpartition (univ : Finset α))] in
private theorem ae_terminalSegregatingLengthsLaw_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (f : (m : ℕ) → Ω → D (sfsHorizon m) Parts)
    (hf : ∀ m, Measurable (f m)) :
    ∀ᵐ x ∂(μ.map (terminalSegregatingLengths f)).toMeasure, ∀ i, 0 ≤ x i := by
  apply ae_all_iff.mpr
  intro i
  have hme := measurable_terminalSegregatingLengths f hf
  apply (ae_map_iff hme.aemeasurable
    (measurableSet_le measurable_const (measurable_pi_apply i))).mpr
  exact Eventually.of_forall fun y => terminalSegregatingLengths_nonneg f y i

private theorem prod_pow_le_sum_pow {ι : Type*} [Fintype ι]
    (e : ι → ℕ) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ∏ i, v i ^ e i ≤ (∑ i, v i) ^ (∑ i, e i) := by
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun i _ => pow_nonneg (hv i) _) fun i _ =>
    pow_le_pow_left₀ (hv i) (single_le_sum (fun j _ => hv j) (mem_univ i)) _

theorem tendsto_twoTypeStationaryUntruncatedLengthLaw_mixed_moment
    {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (η : ℝ≥0) (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * ((N : ℝ) * ε N)))
      atTop (𝓝 (η : ℝ))) (e : SegregatingBins α → ℕ) :
    Tendsto (fun N => ∫ x, ∏ i, x i ^ e i ∂(L N).toMeasure) atTop
      (𝓝 (∫ x, ∏ i, x i ^ e i ∂(excursionUntruncatedLengthLaw η hφ hr).toMeasure)) := by
  let f (x : SegregatingBins α → ℝ) := ∏ i, max (x i) 0 ^ e i
  let g (x : SegregatingBins α → ℝ) := ∑ i, max (x i) 0
  let ν := excursionUntruncatedLengthLaw (α := α) η hφ hr
  let R := lambdaPartitionChain α (excursionLambda η (founderCaptureLaw φ r hφ hr))
  have hweak := tendsto_twoTypeStationaryUntruncatedLengthLaw (α := α)
    w ρ ε hw hρ hε u hu₀ husum hu hφ hr hwlim hρlim hc hεpos η hη
  obtain ⟨s, hs, C, hC⟩ := eventually_twoTypeStationaryUntruncatedLengthLaw_exp_bound (α := α)
    w ρ ε hw hρ hε u hu₀ husum hu hφ hr hwlim hρlim hc hεpos
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hf₀ (x : SegregatingBins α → ℝ) : 0 ≤ f x :=
    prod_nonneg fun i _ => pow_nonneg (le_max_right _ _) _
  have hg₀ (x : SegregatingBins α → ℝ) : 0 ≤ g x := sum_nonneg fun i _ => le_max_right _ _
  have hm := tendsto_integral_of_weak_of_eventually_exponential_bound hweak hf hf₀ hg₀
    (∑ i, e i) (A := 1)
    (fun x => by rw [one_mul]; exact prod_pow_le_sum_pow e _ (fun i => le_max_right _ _)) hs hC
  have he (M : ProbabilityMeasure (SegregatingBins α → ℝ))
      (hM : ∀ᵐ x ∂M.toMeasure, ∀ i, 0 ≤ x i) :
      (∫ x, f x ∂M.toMeasure) = ∫ x, ∏ i, x i ^ e i ∂M.toMeasure := by
    apply integral_congr_ae
    filter_upwards [hM] with x hx
    simp only [f, max_eq_left (hx _)]
  have hν : ∀ᵐ x ∂ν.toMeasure, ∀ i, 0 ≤ x i :=
    ae_terminalSegregatingLengthsLaw_nonneg (excursionSfsSource η hφ hr)
      (excursionSfsHistory η hφ hr)
      (fun m => R.measurable_uncappedJumpHoldPath (sfsHorizon_pos m) id)
  change Tendsto (fun N => ∫ x, f x ∂(L N).toMeasure) atTop (𝓝 (∫ x, f x ∂ν.toMeasure)) at hm
  rw [he ν hν] at hm
  apply hm.congr
  intro N
  exact he (L N) (ae_terminalSegregatingLengthsLaw_nonneg (PopSource N)
    (twoTypeStationarySfsHistory ε N) (fun _ => measurable_integerGridPath _ _))

omit [SecondCountableTopology (Finpartition (univ : Finset α))] in
theorem eventually_twoTypeStationaryUntruncatedSfsLaw_exp_bound
    {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N) (θ : ℝ≥0) :
    ∃ s > 0, ∃ C : ℝ, ∀ᶠ N in atTop,
      Integrable (fun k => Real.exp (s * ∑ i, (k i : ℝ))) ((S θ) N).toMeasure ∧
      (∫ k, Real.exp (s * ∑ i, (k i : ℝ)) ∂((S θ) N).toMeasure) ≤ C := by
  obtain ⟨s₀, hs₀, C, hC⟩ := eventually_twoTypeStationaryUntruncatedLengthLaw_exp_bound (α := α)
    w ρ ε hw hρ hε u hu₀ husum hu hφ hr hwlim hρlim hc hεpos
  let a (s : ℝ) := (θ : ℝ) * (Real.exp s - 1)
  have ha : Continuous a := by dsimp [a]; fun_prop
  have ha₀ : a 0 = 0 := by simp [a]
  have hn : ∀ᶠ s : ℝ in 𝓝 0, a s < s₀ :=
    (ha.continuousAt.tendsto.eventually_lt_const (by rwa [ha₀]))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hn
  let s := δ / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsmall : a s ≤ s₀ := (hball (y := s) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.le]
    dsimp [s]
    linarith)).le
  refine ⟨s, hs, C, ?_⟩
  filter_upwards [hC] with N hN
  let g (x : SegregatingBins α → ℝ) := ∑ i, max (x i) 0
  have hg : ∀ x, 0 ≤ g x := fun x => sum_nonneg fun i _ => le_max_right _ _
  have hl (x : SegregatingBins α → ℝ) :
      Real.exp (a s * g x) ≤ Real.exp (s₀ * g x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsmall (hg x))
  have hme : Measurable (fun x : SegregatingBins α → ℝ => Real.exp (a s * g x)) := by
    dsimp [g]
    fun_prop
  have hi : Integrable (fun x => Real.exp (a s * g x)) (L N).toMeasure :=
    hN.1.mono' hme.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hl x)
  obtain ⟨hmark, he⟩ := finitePoissonCountMixture_integrable_exp_total θ s (L N) hi
  refine ⟨hmark, ?_⟩
  change (∫ k, Real.exp (s * ∑ i, (k i : ℝ))
    ∂(finitePoissonCountMixture θ (L N)).toMeasure) ≤ C
  rw [he]
  exact (integral_mono hi hN.1 hl).trans hN.2

theorem tendsto_twoTypeStationaryUntruncatedSfsLaw_mixed_moment
    {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (η : ℝ≥0) (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * ((N : ℝ) * ε N)))
      atTop (𝓝 (η : ℝ))) (θ : ℝ≥0) (e : SegregatingBins α → ℕ) :
    Tendsto (fun N => ∫ k, ∏ i, (k i : ℝ) ^ e i ∂((S θ) N).toMeasure) atTop
      (𝓝 (∫ k, ∏ i, (k i : ℝ) ^ e i ∂(excursionUntruncatedSfsLaw θ η hφ hr).toMeasure)) := by
  let ν := excursionUntruncatedSfsLaw (α := α) θ η hφ hr
  have hweak : Tendsto (S θ) atTop (𝓝 ν) := by
    refine tendsto_probabilityMeasure_of_event_difference (μ := fun _ => ν) tendsto_const_nhds ?_
    intro F _
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [eventually_uniform_event_twoTypeStationaryUntruncatedSfsLaw (α := α)
      w ρ ε hw hρ hε u hu₀ husum hu hφ hr hwlim hρlim hc hεpos η hη θ hδ] with N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)]
    exact hN F
  obtain ⟨s, hs, C, hC⟩ := eventually_twoTypeStationaryUntruncatedSfsLaw_exp_bound (α := α)
    w ρ ε hw hρ hε u hu₀ husum hu hφ hr hwlim hρlim hc hεpos θ
  exact tendsto_integral_of_weak_of_eventually_exponential_bound hweak
    continuous_of_discreteTopology
    (fun k => prod_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg (k i)) _)
    (fun k => sum_nonneg fun i _ => Nat.cast_nonneg (k i))
    (∑ i, e i) (A := 1) (fun k => by
      rw [one_mul]
      exact prod_pow_le_sum_pow e _ (fun i => Nat.cast_nonneg (k i))) hs hC

end Rhone.Coalescent
