/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.PaintboxRestriction
public import Rhone.Coalescent.ExchangeablePartition.PartitionRateFamilyRegularization

/-! # Infinite Xi partition laws from consistent finite paintbox generators -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Set Function Rhone.MarkovChain
open scoped NNReal ENNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

/-- Source: schweinsberg2000, Thm 2, eq. (11); schweinsberg2000, sec. 3, Prop. 12, pp. 10–12. -/
noncomputable def xiPartitionFamily (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    Rhone.Coalescent.PartitionRateFamily where
  chains n := xiPartitionChain (α := Fin n) Ξ
  sampling e := xiPartitionChain_lumps_restrictAlong Ξ e

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem xiPartitionFamily_coarsens (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    Rhone.Coalescent.PartitionRateFamily.Coarsens (xiPartitionFamily Ξ) := by
  intro n π σ h
  exact xiPartitionChain_Q_zero_of_not_le Ξ π σ h

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
noncomputable def xiProcessLaw (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    Measure (ℝ≥0 → EInf) := (xiPartitionFamily Ξ).processLaw

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
instance xiProcessLaw_isProbabilityMeasure (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    IsProbabilityMeasure (xiProcessLaw Ξ) :=
  (xiPartitionFamily Ξ).processLaw_probability

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem xiProcessLaw_existsUnique (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    ∃! μ : Measure (ℝ≥0 → EInf), IsProbabilityMeasure μ ∧
      ∀ n : ℕ, (xiPartitionChain (α := Fin n) Ξ).HasFDD ⊥ μ
        (fun t p => Rhone.Coalescent.finitePartitionOfSetoid (restrictInf n (p t))) :=
  (xiPartitionFamily Ξ).processLaw_existsUnique

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem xiProcessLaw_hasFDD_sampling (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {n : ℕ} (e : Fin n ↪ ℕ) :
    (xiPartitionChain (α := Fin n) Ξ).HasFDD ⊥ (xiProcessLaw Ξ)
      (fun t p => Rhone.Coalescent.finitePartitionOfSetoid (Setoid.comap e (p t))) :=
  (xiPartitionFamily Ξ).processLaw_hasFDD_sampling e

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem xiProcessLaw_exchangeable (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (σ : Equiv.Perm ℕ) :
    (xiProcessLaw Ξ).map (fun p t => permAction σ (p t)) = xiProcessLaw Ξ :=
  (xiPartitionFamily Ξ).processLaw_exchangeable σ

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
@[instance_reducible]
noncomputable def xiProcess (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (t : ℝ≥0) (p : ℝ≥0 → EInf) : EInf :=
  (xiPartitionFamily Ξ).regularizedProcess t p

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem xiProcess_correct (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    IsProbabilityMeasure (xiProcessLaw Ξ) ∧
      Measurable (fun z : ℝ≥0 × (ℝ≥0 → EInf) => xiProcess Ξ z.1 z.2) ∧
      (∀ p : ℝ≥0 → EInf, Monotone (fun t => xiProcess Ξ t p)) ∧
      (∀ (n : ℕ) (e : Fin n ↪ ℕ), (xiPartitionChain (α := Fin n) Ξ).HasFDD ⊥ (xiProcessLaw Ξ)
        (fun t p => Rhone.Coalescent.finitePartitionOfSetoid (Setoid.comap e (xiProcess Ξ t p)))) :=
  (xiPartitionFamily Ξ).regularizedProcess_correct (xiPartitionFamily_coarsens Ξ)

end Rhone.Coalescent.ExchangeablePartition
