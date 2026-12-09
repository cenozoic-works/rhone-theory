/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.StationarySegregatingLengths
public import Rhone.Probability.FiniteLaws.FinitePoissonMixtureTruncation

/-! # The segregating mutation law from converging absorbed genealogies -/

@[expose] public section

namespace Rhone.Coalescent

open Filter Finset MeasureTheory ProbabilityTheory Rhone.MarkovChain Rhone.Probability
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped NNReal Topology

variable {α Ω : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace Ω]
local notation "Parts" => Finpartition (univ : Finset α)

def sfsHorizon (m : ℕ) : ℝ := (m : ℝ) + 1

theorem sfsHorizon_pos (m : ℕ) : 0 < sfsHorizon m := by unfold sfsHorizon; positivity

theorem monotone_sfsHorizon : Monotone sfsHorizon := by
  intro m n h
  unfold sfsHorizon
  exact add_le_add_left (Nat.cast_le.mpr h) 1

def sfsEndpoint (m : ℕ) : Set.Icc (0 : ℝ) (sfsHorizon m) :=
  ⟨sfsHorizon m, (sfsHorizon_pos m).le, le_rfl⟩

variable [MetricSpace (Finpartition (univ : Finset α))]
  [BorelSpace (Finpartition (univ : Finset α))]
  [∀ m : ℕ, MeasurableSpace (D (sfsHorizon m) (Finpartition (univ : Finset α)))]
  [∀ m : ℕ, BorelSpace (D (sfsHorizon m) (Finpartition (univ : Finset α)))]

noncomputable def terminalSegregatingLengths
    (path : (m : ℕ) → Ω → D (sfsHorizon m) Parts) : Ω → SegregatingBins α → ℝ :=
  firstSuccessfulTruncation (fun m x => path m x (sfsEndpoint m) = ⊤)
    (fun m x => truncatedSegregatingLengths (path m x)) 0

theorem measurable_terminalSegregatingLengths
    (path : (m : ℕ) → Ω → D (sfsHorizon m) Parts) (hp : ∀ m, Measurable (path m)) :
    Measurable (terminalSegregatingLengths path) :=
  measurable_firstSuccessfulTruncation _ _ _
    (fun m => ((measurable_skorokhod_eval_finite (sfsEndpoint m)).comp (hp m))
      (measurableSet_singleton _))
    (fun m => (measurable_truncatedSegregatingLengths (sfsHorizon_pos m).le).comp (hp m))

def sfsNotAbsorbed (path : (m : ℕ) → Ω → D (sfsHorizon m) Parts) (m : ℕ) : Set Ω :=
  {x | path m x (sfsEndpoint m) ≠ ⊤}

omit [BorelSpace (Finpartition (univ : Finset α))] in
theorem measurableSet_sfsNotAbsorbed (path : (m : ℕ) → Ω → D (sfsHorizon m) Parts)
    (hp : ∀ m, Measurable (path m)) (m : ℕ) : MeasurableSet (sfsNotAbsorbed path m) :=
  ((measurable_skorokhod_eval_finite (sfsEndpoint m)).comp (hp m))
    (measurableSet_singleton _).compl

def CoherentCoarsening (path : (m : ℕ) → Ω → D (sfsHorizon m) Parts) (x : Ω) : Prop :=
  (∀ m, Monotone (fun t : Set.Icc (0 : ℝ) (sfsHorizon m) => path m x t)) ∧
  (∀ (m n : ℕ) (s : Set.Icc (0 : ℝ) (sfsHorizon m)) (t : Set.Icc (0 : ℝ) (sfsHorizon n)),
    (s : ℝ) = t → path m x s = path n x t)

omit [MeasurableSpace Ω] [BorelSpace (Finpartition (univ : Finset α))]
  [∀ m : ℕ, MeasurableSpace (D (sfsHorizon m) (Finpartition (univ : Finset α)))]
  [∀ m : ℕ, BorelSpace (D (sfsHorizon m) (Finpartition (univ : Finset α)))] in
theorem terminalSegregatingLengths_eq_of_absorbed
    (path : (m : ℕ) → Ω → D (sfsHorizon m) Parts) (x : Ω) (m : ℕ)
    (hp : CoherentCoarsening path x) (ha : x ∉ sfsNotAbsorbed path m) :
    terminalSegregatingLengths path x = truncatedSegregatingLengths (path m x) := by
  classical
  have htop : path m x (sfsEndpoint m) = ⊤ := not_not.mp ha
  apply firstSuccessfulTruncation_eq_of_success _ _ _ _ _ htop
  intro n hnm hn
  apply truncatedSegregatingLengths_eq_of_overlap (monotone_sfsHorizon hnm) _ _
    (hp.2 n m)
  intro u hu
  let t : Set.Icc (0 : ℝ) (sfsHorizon m) :=
    ⟨sfsHorizon n, (sfsHorizon_pos n).le, monotone_sfsHorizon hnm⟩
  have ht : path m x t = ⊤ := (hp.2 n m (sfsEndpoint n) t rfl).symm.trans hn
  exact top_le_iff.mp (ht ▸ hp.1 m (show t ≤ u from hu.le))

noncomputable def terminalSegregatingSfsLaw (θ : ℝ≥0) (μ : ProbabilityMeasure Ω)
    (path : (m : ℕ) → Ω → D (sfsHorizon m) Parts) :
    ProbabilityMeasure (SegregatingBins α → ℕ) :=
  finitePoissonCountMixture θ (μ.map (terminalSegregatingLengths path))

theorem abs_terminalSegregatingSfsLaw_sub_le (θ : ℝ≥0) (μ : ProbabilityMeasure Ω)
    (path : (m : ℕ) → Ω → D (sfsHorizon m) Parts) (hp : ∀ m, Measurable (path m))
    (hc : ∀ᵐ x ∂μ.toMeasure, CoherentCoarsening path x) (m : ℕ)
    (A : Set (SegregatingBins α → ℕ)) :
    |(terminalSegregatingSfsLaw θ μ path).toMeasure.real A -
      (finitePoissonCountMixture θ
        (μ.map (fun x => truncatedSegregatingLengths (path m x)))).toMeasure.real A| ≤
      μ.toMeasure.real (sfsNotAbsorbed path m) :=
  abs_finitePoissonCountMixture_map_real_sub_le θ μ (measurable_terminalSegregatingLengths path hp)
    ((measurable_truncatedSegregatingLengths (sfsHorizon_pos m).le).comp (hp m))
    (measurableSet_sfsNotAbsorbed path hp m)
    (hc.mono fun x hx ha => terminalSegregatingLengths_eq_of_absorbed path x m hx ha) A

end Rhone.Coalescent
