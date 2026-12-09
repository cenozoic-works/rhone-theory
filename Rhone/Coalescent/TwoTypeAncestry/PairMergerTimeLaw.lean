/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.StationaryPairMergerTimes
public import Rhone.Coalescent.TwoTypeAncestry.Augmented.Monotone
public import Rhone.Coalescent.Lambda.InfiniteLambdaCoarsening
public import Rhone.MarkovChain.PathConvergence.SkorokhodMonotoneSupport

/-! # The first-entry definition of clipped pair times under the two-type path laws -/

@[expose] public section

namespace Rhone.Coalescent

open Filter Finset Matrix MeasureTheory ProbabilityTheory Rhone.MarkovChain TwoTypeLineageState
open Rhone.MarkovChain.TwoTypeAugmented
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped Topology NNReal ENNReal

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

private theorem measurableSet_discrete_monotone {A : Type*} [Finite A] [Preorder A]
    [MeasurableSpace A]
    [DiscreteMeasurableSpace A] : MeasurableSet {p : ℕ → A | Monotone p} := by
  have he : {p : ℕ → A | Monotone p} =
      ⋂ n : ℕ, {p : ℕ → A | p n ≤ p (n + 1)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h n => h (Nat.le_succ n), monotone_nat_of_le_succ⟩
  rw [he]
  refine MeasurableSet.iInter fun n => ?_
  have hm : Measurable (fun p : ℕ → A => (p n, p (n + 1))) :=
    (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
  exact hm (MeasurableSet.of_discrete (s := {z : A × A | z.1 ≤ z.2}))

theorem ae_twoTypeStationaryPhysicalPartitionLaw_monotone
    (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
    (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
    (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i)
    (husum : ∀ N, ∑ i, u N i = 1)
    (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)
    (N : ℕ) :
    ∀ᵐ p ∂twoTypeStationaryPhysicalPartitionLaw (α := α) w ρ ε hw hρ hε u hu₀ husum hu N,
      Monotone p := by
  classical
  unfold twoTypeStationaryPhysicalPartitionLaw
  split_ifs with hN
  · let ρN : unitInterval := ⟨ρ N, hρ N⟩
    let εN : unitInterval := ⟨ε N, hε N⟩
    have hpos := twoTypeStationaryCountWeight_pos (w N) (hw N) ρN εN (u N) (hu₀ N)
      (husum N) (hu N) hN.2.2.2.1 hN.2.2.2.2.1 hN.2.2.2.2.2
    have hpath := stationaryPhysical_pathLaw_map_lineages hN.1 hN.2.1 (w N) (hw N) ρN εN
      (u N) hpos (husum N) (hu N)
    dsimp at hpath
    let F := fun (p : ℕ → PhysicalState N α) t => projectPhysicalLineages (p t).1 (p t).2
    let G := fun (p : ℕ → TwoTypeLineageState N α) t => (p t).partition
    have hf : Measurable (fun x : PhysicalState N α => projectPhysicalLineages x.1 x.2) :=
      Measurable.of_discrete
    have hF : Measurable F := Measurable.of_eval (fun i => hf.comp (measurable_pi_apply i))
    have hg : Measurable (fun x : TwoTypeLineageState N α => x.partition) := Measurable.of_discrete
    have hG : Measurable G := Measurable.of_eval (fun i => hg.comp (measurable_pi_apply i))
    change ∀ᵐ p ∂Measure.map (G ∘ F) _, Monotone p
    rw [← Measure.map_map hG hF, hpath]
    apply (ae_map_iff hG.aemeasurable measurableSet_discrete_monotone).mpr
    let R := (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).stationaryReverse
      (u N) (hu₀ N) (hu N)
    have hchain : chain (α := α) hN.1 (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N) R =
        chainForAll (α := α) (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N) R := by
      simp [chainForAll, hN.1]
    rw [hchain]
    apply (Measure.ae_comp_iff (hG measurableSet_discrete_monotone)).mpr
    exact Eventually.of_forall fun x =>
      chainForAll_ae_monotone_partition (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N) _ x
  · exact (ae_dirac_iff (measurableSet_discrete_monotone (A := Parts))).mpr
      (fun _ _ _ => le_rfl)

variable [MetricSpace (Finpartition (univ : Finset α))]
  [SecondCountableTopology (Finpartition (univ : Finset α))]
  [BorelSpace (Finpartition (univ : Finset α))]
  {T : ℝ} [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
  [BorelSpace (D T (Finpartition (univ : Finset α)))]

private theorem ae_twoTypeStationaryGridProbability_monotone
    (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
    (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
    (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i)
    (husum : ∀ N, ∑ i, u N i = 1)
    (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)
    (hT : 0 < T) {N : ℕ} (hc : 0 < (N : ℝ) * ε N) :
    ∀ᵐ p ∂(twoTypeStationaryGridProbability (α := α) w ρ ε hw hρ hε u hu₀ husum hu hT N).toMeasure,
      Monotone (fun t : Set.Icc (0 : ℝ) T => p t) := by
  change ∀ᵐ p ∂(twoTypeStationaryPhysicalPartitionLaw w ρ ε hw hρ hε u hu₀ husum hu N).map
    (integerGridPath ((N : ℝ) * ε N) hT), Monotone (fun t : Set.Icc (0 : ℝ) T => p t)
  apply (ae_map_iff (measurable_integerGridPath _ _).aemeasurable
    (measurableSet_skorokhod_monotone hT.le)).mpr
  filter_upwards [ae_twoTypeStationaryPhysicalPartitionLaw_monotone
    (α := α) w ρ ε hw hρ hε u hu₀ husum hu N] with p hp
  intro s t hst
  change integerGridPath ((N : ℝ) * ε N) hT p s ≤ integerGridPath ((N : ℝ) * ε N) hT p t
  rw [integerGridPath_apply hc, integerGridPath_apply hc]
  exact hp (Nat.floor_le_floor (div_le_div_of_nonneg_right hst hc.le))

noncomputable def clippedPairMergerInfimumVector (p : D T Parts) (ij : α × α) : ℝ :=
  sInf (insert T (Subtype.val '' {t : Set.Icc (0 : ℝ) T |
    (p t).part ij.1 = (p t).part ij.2}))

omit [SecondCountableTopology (Finpartition (univ : Finset α))]
  [BorelSpace (Finpartition (univ : Finset α))]
  [BorelSpace (D T (Finpartition (univ : Finset α)))] in
private theorem ae_clippedPairMergerTimeVector_eq_infimum
    (μ : Measure (D T Parts)) (hT : 0 ≤ T)
    (hm : ∀ᵐ p ∂μ, Monotone (fun t : Set.Icc (0 : ℝ) T => p t)) :
    clippedPairMergerTimeVector =ᵐ[μ] clippedPairMergerInfimumVector :=
  hm.mono fun p hp => funext (clippedPairMergerTimeVector_eq_sInf hT p hp)

theorem tendsto_twoTypeStationary_clippedPairMergerInfimumVector
    (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
    (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
    (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i)
    (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)
    (husum : ∀ N, ∑ i, u N i = 1) {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (η : ℝ≥0) (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * ((N : ℝ) * ε N)))
      atTop (𝓝 (η : ℝ)))
    (hT : 0 < T) :
    let P := twoTypeStationaryGridProbability (α := α) w ρ ε hw hρ hε u hu₀ husum hu hT
    let ν := (lambdaPartitionChain α (excursionLambda η (founderCaptureLaw φ r hφ hr)))
      |>.pathProbabilityMeasure ⊥ hT
    Tendsto (fun N => (P N).map clippedPairMergerInfimumVector) atTop
      (𝓝 (ν.map clippedPairMergerInfimumVector)) := by
  intro P ν
  have h := tendsto_twoTypeStationary_clippedPairMergerTimeVector
    (α := α) w ρ ε hw hρ hε u hu₀ hu husum hφ hr hwlim hρlim hc hεpos η hη hT
  let Q := lambdaPartitionChain α (excursionLambda η (founderCaptureLaw φ r hφ hr))
  have hm : ∀ᵐ p ∂ν.toMeasure, Monotone (fun t : Set.Icc (0 : ℝ) T => p t) :=
    Q.ae_pathProbabilityMeasure_monotone ⊥ hT
      (lambdaPartitionQ_eq_zero_of_not_le _)
  have hν : ν.map clippedPairMergerTimeVector = ν.map clippedPairMergerInfimumVector :=
    Subtype.ext (Measure.map_congr (ae_clippedPairMergerTimeVector_eq_infimum ν.toMeasure hT.le hm))
  change Tendsto (fun N => (P N).map clippedPairMergerTimeVector) atTop
    (𝓝 (ν.map clippedPairMergerTimeVector)) at h
  rw [hν] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1, hεpos] with N hN he
  have hclock : 0 < (N : ℝ) * ε N := mul_pos (by exact_mod_cast (show 0 < N by omega)) he
  have hmono := ae_twoTypeStationaryGridProbability_monotone (α := α)
    w ρ ε hw hρ hε u hu₀ husum hu hT hclock
  exact Subtype.ext (Measure.map_congr
    (ae_clippedPairMergerTimeVector_eq_infimum (P N).toMeasure hT.le hmono))

end Rhone.Coalescent
