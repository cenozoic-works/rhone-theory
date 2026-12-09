/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Annular.StartedPath

/-! # Exact finite-dimensional laws for the started annular coupling -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory Rhone.Coalescent Rhone.Coalescent.PartitionRateFamily Rhone.MarkovChain
open scoped NNReal

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

private theorem hasFDD_ae_initial_le {S Ω : Type*} [Fintype S] [DecidableEq S] [PartialOrder S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Ω]
    {C : RateChain S} {x : S} {μ : Measure Ω} {X : ℝ≥0 → Ω → S}
    (hQ : ∀ a b, ¬a ≤ b → C.Q a b = 0) (hX : C.HasFDD x μ X) (t : ℝ≥0) :
    ∀ᵐ u ∂μ, x ≤ X t u := by
  let s : Fin 1 → ℝ≥0 := fun _ => t
  let f (u : Ω) (i : Fin 1) := X (s i) u
  have hf : Measurable f := Measurable.of_eval fun i => hX.measurable (s i)
  have he : ∀ᵐ v ∂C.fdd x (fun i => (s i : ℝ)), x ≤ v 0 := by
    apply ae_iff_of_countable.mpr
    intro v hv
    by_contra! hn
    apply hv
    rw [RateChain.fdd_apply_singleton, RateChain.fddMass_one,
      finiteChain_semigroup_eq_zero_of_not_le C hQ _ _ _ hn, ENNReal.ofReal_zero]
  rw [← hX.map_fdd 1 s monotone_const] at he
  exact ae_of_ae_map hf.aemeasurable he

private theorem xiAnnularGraphicalPath_rank_hasFDD (Ξ : Measure RankedMass)
    [IsFiniteMeasure Ξ] (b : ℕ) :
    (xiPartitionChain (α := Fin b) Ξ).HasFDD ⊥
      (xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ))
      (fun t u => transitionPrefix b (xiAnnularGraphicalPath u t)) := by
  let Y (t : ℝ≥0) (p : ℝ≥0 → EInf) := transitionPrefix b (p t)
  have hY := (xiPartitionFamily Ξ).processLaw_hasFDD b
  have hm (t : ℝ≥0) : Measurable (Y t) := hY.measurable t
  refine ⟨fun t => (hm t).comp measurable_xiAnnularGraphicalPath, ?_⟩
  intro k t ht
  let g (p : ℝ≥0 → EInf) (i : Fin k) := Y (t i) p
  have hg : Measurable g := Measurable.of_eval fun i => hm (t i)
  change ((xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ)).map
    (g ∘ xiAnnularGraphicalPath)) = _
  rw [← Measure.map_map hg measurable_xiAnnularGraphicalPath,
    xiAnnularGraphicalPath_map_eq_xiProcessLaw]
  exact hY.map_fdd k t ht

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalPathFrom_hasFDD (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (R : EInf) (n : ℕ) :
    (xiPartitionChain (α := Fin n) Ξ).HasFDD (transitionPrefix n R)
      (xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ))
      (fun t u => transitionPrefix n (xiAnnularGraphicalPathFrom R u t)) := by
  let F := xiPartitionFamily Ξ
  let ν := processLaw_from F R
  let μ := xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ)
  let π := transitionPrefix n R
  let b := (xiInitialRepresentatives π).card
  let e := xiInitialRankSection π
  let Y (t : ℝ≥0) (p : ℝ≥0 → EInf) := transitionPrefix n (p t)
  let X (t : ℝ≥0) (u : XiAnnularGraphicalInput) :=
    transitionPrefix b (xiAnnularGraphicalPath u t)
  have hY : (xiPartitionChain (α := Fin n) Ξ).HasFDD π ν Y :=
    processLaw_hasFDD_from F R n
  have hX : (xiPartitionChain (α := Fin b) Ξ).HasFDD ⊥ μ X :=
    xiAnnularGraphicalPath_rank_hasFDD Ξ b
  have hYL := (xiPartitionChain_lumps_restrictAlong Ξ e).hasFDD_comp hY
  rw [show restrictAlong e π = ⊥ from restrictAlong_xiInitialRankSection_self π] at hYL
  have hmeas : Measurable (xiInitialBlockPullback π) := Measurable.of_discrete
  have he (t : ℝ≥0) (u : XiAnnularGraphicalInput) :
      transitionPrefix n (xiAnnularGraphicalPathFrom R u t) = xiInitialBlockPullback π (X t u) :=
    transitionPrefix_xiInitialBlockInflate R (xiAnnularGraphicalPath u t) n
  simp only [he]
  refine ⟨fun t => hmeas.comp (hX.measurable t), ?_⟩
  intro k t ht
  let g (q : Fin k → XiPrefixState b) (j : Fin k) := xiInitialBlockPullback π (q j)
  have hg : Measurable g := Measurable.of_eval fun j => hmeas.comp (measurable_pi_apply j)
  let L (p : ℝ≥0 → EInf) (i : Fin k) := restrictAlong e (Y (t i) p)
  have hL : Measurable L := Measurable.of_eval fun i => hYL.measurable (t i)
  let A (u : XiAnnularGraphicalInput) (i : Fin k) := X (t i) u
  have hA : Measurable A := Measurable.of_eval fun i => hX.measurable (t i)
  have hsame : μ.map A = ν.map L := by
    exact (hX.map_fdd k t ht).trans (hYL.map_fdd k t ht).symm
  have ha (j : Fin k) : ∀ᵐ p ∂ν, π ≤ Y (t j) p :=
    hasFDD_ae_initial_le (xiPartitionChain_Q_zero_of_not_le Ξ) hY (t j)
  have hp : g ∘ L =ᵐ[ν] fun p j => Y (t j) p := by
    filter_upwards [ae_all_iff.mpr ha] with p hp
    funext j
    exact xiInitialBlockPullback_restrict_representatives (hp j)
  change μ.map (g ∘ A) = _
  rw [← Measure.map_map hg hA, hsame, Measure.map_map hg hL, Measure.map_congr hp]
  exact hY.map_fdd k t ht

end Rhone.Coalescent.ExchangeablePartition
