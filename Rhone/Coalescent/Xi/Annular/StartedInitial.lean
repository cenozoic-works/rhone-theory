/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Annular.StartedPath

/-! # Every initial partition is recovered at time zero on the same event -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory Rhone.Coalescent Rhone.Coalescent.PartitionRateFamily Rhone.MarkovChain
open scoped NNReal

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

private theorem hasFDD_ae_eq_initial {S Ω : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Ω]
    {C : RateChain S} {x : S} {μ : Measure Ω} {X : ℝ≥0 → Ω → S}
    (hX : C.HasFDD x μ X) : ∀ᵐ u ∂μ, X 0 u = x := by
  let t : Fin 1 → ℝ≥0 := fun _ => 0
  let f (u : Ω) (i : Fin 1) := X (t i) u
  have hf : Measurable f := Measurable.of_eval fun i => hX.measurable (t i)
  have he : ∀ᵐ v ∂C.fdd x (fun i => (t i : ℝ)), v 0 = x := by
    apply ae_iff_of_countable.mpr
    intro v hv
    by_contra! hn
    apply hv
    rw [RateChain.fdd_apply_singleton, RateChain.fddMass_one]
    change ENNReal.ofReal (C.semigroup 0 x (v 0)) = 0
    rw [C.semigroup_zero, Matrix.one_apply, ite_eq_right hn.symm, ENNReal.ofReal_zero]
  rw [← hX.map_fdd 1 t monotone_const] at he
  exact ae_of_ae_map hf.aemeasurable he

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalInputLaw_ae_start_all (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    ∀ᵐ u ∂xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ), ∀ R : EInf,
      xiAnnularGraphicalPathFrom R u 0 = R := by
  let μ := xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ)
  have ha : ∀ᵐ u ∂μ, ∀ n, xiAnnularGraphicalPrefix u n 0 = ⊥ :=
    ae_all_iff.mpr fun n => hasFDD_ae_eq_initial (xiAnnularGraphicalPrefix_hasFDD Ξ n)
  filter_upwards [ha, xiAnnularGraphicalInputLaw_ae_restrict Ξ (xiKingmanRate Ξ)] with u h hres
  intro R
  apply eq_ofCompatible
  intro n
  let π := transitionPrefix n R
  let b := (xiInitialRepresentatives π).card
  have hB : transitionPrefix b (xiAnnularGraphicalPath u 0) = ⊥ := by
    rw [transitionPrefix, (hres b 0).2 0 le_rfl, finitePartitionOfSetoid_finpartitionSetoid, h b]
  change restrictInf n (xiInitialBlockInflate R (xiAnnularGraphicalPath u 0)) = restrictInf n R
  rw [restrictInf_xiInitialBlockInflate]
  change finpartitionSetoid (xiInitialBlockPullback π (transitionPrefix b
    (xiAnnularGraphicalPath u 0))) = restrictInf n R
  rw [hB, xiInitialBlockPullback_bot]
  exact finpartitionSetoid_finitePartitionOfSetoid _

end Rhone.Coalescent.ExchangeablePartition
