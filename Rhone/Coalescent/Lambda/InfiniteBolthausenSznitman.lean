/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Lambda.InfiniteLambdaProcess
public import Rhone.Coalescent.ExchangeablePartition.PaintboxMeasure

/-! # Infinite Bolthausen-Sznitman law and exchangeable Lambda path laws -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory MarkovChain Finset ExchangeablePartition
open scoped NNReal ENNReal ExchangeablePartition
attribute [local instance] observationFiniteStateMeasurableSpace
  observationFiniteStateDiscreteMeasurableSpace

/-- Source: berestycki2009, sec. 3.1, Definition 3.1, p. 65. -/
theorem infiniteLambdaProcessLaw_exchangeable {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (σ : Equiv.Perm ℕ) :
    (infiniteLambdaProcessLaw hΛ).map (fun p t => permAction σ (p t)) =
      infiniteLambdaProcessLaw hΛ := by
  apply infiniteLambdaProcessLaw_unique hΛ
  intro T n
  have hp : Measurable (fun (p : ℝ≥0 → EInf) t => permAction σ (p t)) :=
    measurable_pi_iff.2 fun t => (measurable_permAction σ).comp (measurable_pi_apply t)
  have hm : Measurable (fun (p : ℝ≥0 → EInf) (t : T) =>
      finitePartitionOfSetoid (restrictInf n (p t.val))) :=
    measurable_pi_iff.2 fun t => (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
      ((measurable_restrictInf n).comp (measurable_pi_apply t.val))
  rw [Measure.map_map hm hp]
  let e : Fin n ↪ ℕ :=
    ⟨fun i => σ.symm i, σ.symm.injective.comp Fin.val_injective⟩
  exact infiniteLambdaProcessLaw_finiteSampling hΛ T e

/-- Source: berestycki2009, sec. 3.1, Definition 3.1, p. 65. -/
theorem infiniteLambdaProcessLaw_existsUnique {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) :
    ∃! μ : Measure (ℝ≥0 → EInf), IsProbabilityMeasure μ ∧
      ∀ (T : Finset ℝ≥0) (n : ℕ), μ.map
        (fun (p : ℝ≥0 → EInf) (t : T) =>
          finitePartitionOfSetoid (restrictInf n (p t.val))) =
            (lambdaPartitionChain (Fin n) Λ).fddFinset ⊥ T := by
  exact ⟨infiniteLambdaProcessLaw hΛ,
    ⟨infiniteLambdaProcessLaw_probability hΛ, infiniteLambdaProcessLaw_finiteTimeSample hΛ⟩,
    fun μ hμ => infiniteLambdaProcessLaw_unique hΛ μ hμ.2⟩

/-- Source: berestycki2009, sec. 3.1.4, 2, eq. (62), p. 72. -/
noncomputable def infiniteBolthausenSznitmanLaw : Measure (ℝ≥0 → EInf) :=
  infiniteLambdaProcessLaw volume_restrict_Icc_ne_top

/-- Source: berestycki2009, sec. 3.1.4, 2, eq. (62), p. 72. -/
theorem infiniteBolthausenSznitmanLaw_probability :
    IsProbabilityMeasure infiniteBolthausenSznitmanLaw :=
  infiniteLambdaProcessLaw_probability volume_restrict_Icc_ne_top

/-- Source: berestycki2009, sec. 3.1.4, 2, eq. (62), p. 72. -/
theorem infiniteBolthausenSznitmanLaw_finiteTimeSample (T : Finset ℝ≥0) (n : ℕ) :
    infiniteBolthausenSznitmanLaw.map
      (fun (p : ℝ≥0 → EInf) (t : T) => finitePartitionOfSetoid (restrictInf n (p t.val))) =
      (bolthausenSznitmanChain (Fin n)).fddFinset ⊥ T :=
  infiniteLambdaProcessLaw_finiteTimeSample volume_restrict_Icc_ne_top T n

/-- Source: berestycki2009, sec. 3.1.4, 2, eq. (62), p. 72. -/
theorem infiniteBolthausenSznitmanLaw_finiteSampling (T : Finset ℝ≥0)
    {n : ℕ} (e : Fin n ↪ ℕ) :
    infiniteBolthausenSznitmanLaw.map
      (fun (p : ℝ≥0 → EInf) (t : T) => finitePartitionOfSetoid (Setoid.comap e (p t.val))) =
      (bolthausenSznitmanChain (Fin n)).fddFinset ⊥ T :=
  infiniteLambdaProcessLaw_finiteSampling volume_restrict_Icc_ne_top T e

/-- Source: berestycki2009, sec. 3.1.4, 2, eq. (62), p. 72. -/
theorem infiniteBolthausenSznitmanLaw_exchangeable (σ : Equiv.Perm ℕ) :
    infiniteBolthausenSznitmanLaw.map (fun p t => permAction σ (p t)) =
      infiniteBolthausenSznitmanLaw :=
  infiniteLambdaProcessLaw_exchangeable volume_restrict_Icc_ne_top σ

/-- Source: berestycki2009, sec. 3.1.4, 2, eq. (62), p. 72. -/
theorem infiniteBolthausenSznitmanLaw_unique (μ : Measure (ℝ≥0 → EInf))
    (hμ : ∀ (T : Finset ℝ≥0) (n : ℕ), μ.map
      (fun (p : ℝ≥0 → EInf) (t : T) => finitePartitionOfSetoid (restrictInf n (p t.val))) =
        (bolthausenSznitmanChain (Fin n)).fddFinset ⊥ T) :
    μ = infiniteBolthausenSznitmanLaw :=
  infiniteLambdaProcessLaw_unique volume_restrict_Icc_ne_top μ hμ

/-- Source: berestycki2009, sec. 3.1.4, 2, eq. (62), p. 72. -/
theorem infiniteBolthausenSznitmanLaw_existsUnique :
    ∃! μ : Measure (ℝ≥0 → EInf), IsProbabilityMeasure μ ∧
      ∀ (T : Finset ℝ≥0) (n : ℕ) (e : Fin n ↪ ℕ), μ.map
        (fun (p : ℝ≥0 → EInf) (t : T) =>
          finitePartitionOfSetoid (Setoid.comap e (p t.val))) =
            (bolthausenSznitmanChain (Fin n)).fddFinset ⊥ T := by
  refine ⟨infiniteBolthausenSznitmanLaw,
    ⟨infiniteBolthausenSznitmanLaw_probability,
      fun T _ e => infiniteBolthausenSznitmanLaw_finiteSampling T e⟩, ?_⟩
  intro μ hμ
  apply infiniteBolthausenSznitmanLaw_unique
  intro T n
  exact hμ.2 T n ⟨fun i => i.val, Fin.val_injective⟩

end Rhone.Coalescent
