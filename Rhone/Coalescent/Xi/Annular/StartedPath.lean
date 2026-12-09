/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.XiGenerator.InitialBlockPullback
public import Rhone.Coalescent.Xi.Annular.CompleteLaw
public import Rhone.Coalescent.ExchangeablePartition.PartitionRateFamilyInitial

/-! # Started paths on common clocks indexed by initial block rank -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory Rhone.Coalescent Rhone.Coalescent.PartitionRateFamily Topology
open scoped NNReal ExchangeablePartition

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiInitialBlockInflatePrefix {n : ℕ} (π : XiPrefixState n) (q : EInf) : XiPrefixState n :=
  xiInitialBlockPullback π (transitionPrefix (xiInitialRepresentatives π).card q)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiInitialBlockInflatePrefix_restrictAlong {m n : ℕ} (h : m ≤ n)
    (π : XiPrefixState n) (q : EInf) :
    restrictAlong (Fin.castLE h) (xiInitialBlockInflatePrefix π q) =
      xiInitialBlockInflatePrefix (restrictAlong (Fin.castLE h) π) q := by
  unfold xiInitialBlockInflatePrefix
  let h' := xiInitialRepresentatives_card_restrictAlong_le h π
  have he : restrictAlong (Fin.castLE h') (transitionPrefix _ q) = transitionPrefix _ q :=
    restrictAlong_transitionPrefix h' q
  rw [xiInitialBlockPullback_restrictAlong, he]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
@[instance_reducible]
def xiInitialBlockInflate (R q : EInf) : EInf :=
  infinitePartitionOfObservations (fun n => xiInitialBlockInflatePrefix (transitionPrefix n R) q)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem restrictInf_xiInitialBlockInflate (R q : EInf) (n : ℕ) :
    restrictInf n (xiInitialBlockInflate R q) =
      finpartitionSetoid (xiInitialBlockInflatePrefix (transitionPrefix n R) q) := by
  apply infinitePartitionOfObservations_restrict
  intro m
  rw [restrictLast_eq_restrictAlong]
  have he := xiInitialBlockInflatePrefix_restrictAlong (Nat.le_succ m)
    (transitionPrefix (m + 1) R) q
  exact he.trans (congrArg (fun π => xiInitialBlockInflatePrefix π q)
    (restrictAlong_transitionPrefix (Nat.le_succ m) R))

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem transitionPrefix_xiInitialBlockInflate (R q : EInf) (n : ℕ) :
    transitionPrefix n (xiInitialBlockInflate R q) =
      xiInitialBlockInflatePrefix (transitionPrefix n R) q := by
  rw [transitionPrefix, restrictInf_xiInitialBlockInflate,
    finitePartitionOfSetoid_finpartitionSetoid]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem measurable_xiInitialBlockInflatePrefix (n : ℕ) :
    Measurable (fun z : XiPrefixState n × EInf => xiInitialBlockInflatePrefix z.1 z.2) := by
  apply measurable_from_prod_countable_right
  intro π
  exact (Measurable.of_discrete (f := xiInitialBlockPullback π)).comp
    (measurable_transitionPrefix (xiInitialRepresentatives π).card)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem measurable_xiInitialBlockInflate :
    Measurable (fun z : EInf × EInf => xiInitialBlockInflate z.1 z.2) := by
  let f (z : EInf × EInf) (n : ℕ) := xiInitialBlockInflatePrefix (transitionPrefix n z.1) z.2
  have hf : Measurable f := Measurable.of_eval fun n => by
    let g (z : EInf × EInf) : XiPrefixState n × EInf := (transitionPrefix n z.1, z.2)
    have hg : Measurable g := ((measurable_transitionPrefix n).comp measurable_fst).prodMk
      measurable_snd
    exact (measurable_xiInitialBlockInflatePrefix n).comp (f := g) hg
  change Measurable (infinitePartitionOfObservations ∘ f)
  exact measurable_infinitePartitionOfObservations.comp hf

local instance (n : ℕ) : TopologicalSpace (Setoid (Fin n)) := ⊥
local instance (n : ℕ) : DiscreteTopology (Setoid (Fin n)) := ⟨rfl⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem continuous_xiInitialBlockInflate (R : EInf) :
    Continuous (xiInitialBlockInflate R) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  apply tendsto_partitionPrefix_iff.mpr
  intro n
  let π := transitionPrefix n R
  let j := (xiInitialRepresentatives π).card
  let f (y : Setoid (Fin j)) := finpartitionSetoid
    (xiInitialBlockPullback π (finitePartitionOfSetoid y))
  have hf : Continuous f := continuous_of_discreteTopology
  have he (y : EInf) : restrictInf n (xiInitialBlockInflate R y) = f (restrictInf j y) :=
    restrictInf_xiInitialBlockInflate R y n
  have hlim : Tendsto (fun y => f (restrictInf j y)) (𝓝 q) (𝓝 (f (restrictInf j q))) :=
    (hf.comp (continuous_restrictInf j)).continuousAt (x := q)
  simpa only [he] using hlim

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
@[instance_reducible]
def xiAnnularGraphicalPathFrom (R : EInf) (u : XiAnnularGraphicalInput) (t : ℝ≥0) : EInf :=
  xiInitialBlockInflate R (xiAnnularGraphicalPath u t)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem measurable_xiAnnularGraphicalPathFrom :
    Measurable (fun z : EInf × XiAnnularGraphicalInput => xiAnnularGraphicalPathFrom z.1 z.2) := by
  apply Measurable.of_eval
  intro t
  let f (z : EInf × XiAnnularGraphicalInput) := (z.1, xiAnnularGraphicalPath z.2 t)
  have hf : Measurable f := measurable_fst.prodMk
    (((measurable_pi_apply t).comp measurable_xiAnnularGraphicalPath).comp measurable_snd)
  exact measurable_xiInitialBlockInflate.comp (f := f) hf

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem measurable_xiAnnularGraphicalPathFrom_fixed (R : EInf) :
    Measurable (xiAnnularGraphicalPathFrom R) := by
  let f (u : XiAnnularGraphicalInput) : EInf × XiAnnularGraphicalInput := (R, u)
  have hf : Measurable f := measurable_const.prodMk measurable_id
  exact measurable_xiAnnularGraphicalPathFrom.comp (f := f) hf

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalInputLaw_ae_started_cadlag (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (κ : ℝ≥0) :
    ∀ᵐ u ∂xiAnnularGraphicalInputLaw Ξ κ, ∀ R : EInf,
      IsCadlag (xiAnnularGraphicalPathFrom R u) := by
  filter_upwards [xiAnnularGraphicalInputLaw_ae_cadlag Ξ κ] with u hu
  exact fun R => hu.continuous_comp (continuous_xiInitialBlockInflate R)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem restrictInf_xiAnnularGraphicalPathFrom_eq_of_initial_prefix_eq
    (u : XiAnnularGraphicalInput) {R S : EInf} {n : ℕ} (h : restrictInf n R = restrictInf n S)
    (t : ℝ≥0) :
    restrictInf n (xiAnnularGraphicalPathFrom R u t) =
      restrictInf n (xiAnnularGraphicalPathFrom S u t) := by
  simp only [xiAnnularGraphicalPathFrom, restrictInf_xiInitialBlockInflate,
    show transitionPrefix n R = transitionPrefix n S from congrArg finitePartitionOfSetoid h]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalInputLaw_ae_started_stabilization (Ξ : Measure RankedMass)
    [IsFiniteMeasure Ξ] (κ : ℝ≥0) :
    ∀ᵐ u ∂xiAnnularGraphicalInputLaw Ξ κ, ∀ (π : EInf) (n : ℕ) (T : ℝ≥0),
      ∃ M : ℕ, ∀ m ≥ M, ∀ t ≤ T,
        let r := transitionPrefix n π
        let b := (xiInitialRepresentatives r).card
        transitionPrefix n (xiAnnularGraphicalPathFrom π u t) =
          xiInitialBlockPullback r (xiTruncatedAnnularGraphicalPrefix u b m t) := by
  filter_upwards [xiAnnularGraphicalInputLaw_ae_stabilization Ξ κ,
    xiAnnularGraphicalInputLaw_ae_restrict Ξ κ] with u hstab hres
  intro π n T
  let r := transitionPrefix n π
  let b := (xiInitialRepresentatives r).card
  obtain ⟨M, hM⟩ := hstab b T
  refine ⟨M, fun m hm t ht => ?_⟩
  rw [xiAnnularGraphicalPathFrom, transitionPrefix_xiInitialBlockInflate]
  change xiInitialBlockPullback r (transitionPrefix b (xiAnnularGraphicalPath u t)) =
    xiInitialBlockPullback r (xiTruncatedAnnularGraphicalPrefix u b m t)
  have hB : transitionPrefix b (xiAnnularGraphicalPath u t) = xiAnnularGraphicalPrefix u b t := by
    rw [transitionPrefix, (hres b T).2 t ht, finitePartitionOfSetoid_finpartitionSetoid]
  rw [hB, hM m hm t ht]

end Rhone.Coalescent.ExchangeablePartition
