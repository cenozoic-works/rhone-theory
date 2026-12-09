/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.SharedClock.MeshRectangularClock
public import Rhone.Coalescent.Xi.SharedClock.MeshMergedChronology
public import Rhone.Probability.PoissonGeneratingFunction

/-! # Clock initial conditions and mesh arrays under the tagged driver -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory ProbabilityTheory Rhone.MarkovChain Rhone.Probability
open scoped ENNReal NNReal

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem poissonCommonClockLaw_right_ae_start_zero (r : ℝ≥0) (hr : 0 < r) :
    ∀ᵐ z ∂poissonCommonClockLaw r, poissonClockRightContinuous z 0 = 0 := by
  let t : Fin 1 → ℝ≥0 := fun _ => 0
  have hi (i : Fin 1) : xiPoissonObservationIntervals t monotone_const i = 0 := by
    have he : i = 0 := Fin.fin_one_eq_zero i
    subst i
    ext
    exact sub_self (0 : ℝ)
  have h := poissonCommonClockLaw_map_increments r hr t monotone_const
  have hm : Measurable (fun (z : ℝ≥0 → ℕ) => poissonCountDelta
      (fun i => poissonClockRightContinuous z (t i))) :=
    (measurable_of_countable (poissonCountDelta (k := 1))).comp
      (Measurable.of_eval fun i => (measurable_pi_apply (t i)).comp
        measurable_poissonClockRightContinuous)
  have he := congrArg (Measure.map (fun (u : Fin 1 → ℕ) => u 0)) h
  rw [Measure.map_map (measurable_pi_apply 0) hm, Measure.infinitePi_map_eval, hi, mul_zero,
    poissonMeasure_zero_eq_dirac] at he
  have he' : (poissonCommonClockLaw r).map (fun z => poissonClockRightContinuous z 0) =
      Measure.dirac 0 := by
    convert he using 2
    funext z
    exact (Nat.sub_zero _).symm
  have hA : MeasurableSet ({0} : Set ℕ) := measurableSet_singleton _
  have hmeas := (measurable_pi_apply (0 : ℝ≥0)).comp measurable_poissonClockRightContinuous
  apply (ae_map_iff hmeas.aemeasurable hA).mp
  change ∀ᵐ y ∂(poissonCommonClockLaw r).map (fun z => poissonClockRightContinuous z 0),
    y ∈ ({0} : Set ℕ)
  rw [he', ae_dirac_eq]
  exact rfl

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedGraphicalClockInputLaw_ae_start_zero (Ξ : Measure RankedMass)
    (κ : ℝ≥0) (hκ : 0 < κ) (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0)
    (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) :
    ∀ᵐ u ∂xiSharedGraphicalClockInputLaw Ξ κ,
      ∀ i : XiSharedClockIndex, poissonClockRightContinuous (u.1 i) 0 = 0 := by
  apply ae_all_iff.mpr
  intro i
  have h : 0 < xiSharedClockRate Ξ κ i := by
    cases i
    · exact xiPaintboxEventRate_pos Ξ h₀ hfin
    · exact hκ
  let A : Set (ℝ≥0 → ℕ) := {z | poissonClockRightContinuous z 0 = 0}
  have hA : MeasurableSet A :=
    ((measurable_pi_apply (0 : ℝ≥0)).comp measurable_poissonClockRightContinuous)
      (measurableSet_singleton _)
  have hf : Measurable (fun u : XiSharedClockInput => u.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  change ∀ᵐ u ∂xiSharedGraphicalClockInputLaw Ξ κ, u.1 i ∈ A
  apply (ae_map_iff hf.aemeasurable hA).mp
  rw [(xiSharedGraphicalClockInputLaw_clockCoordinates Ξ κ h₀ hfin).2 i]
  exact poissonCommonClockLaw_right_ae_start_zero _ h

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
abbrev XiSharedTaggedInput (n : ℕ) :=
  (ℝ≥0 → ℕ) × (ℕ → xiSharedClockPrefix n × (ℕ → ℕ))

local instance (n : ℕ) : MeasurableSpace (xiSharedClockPrefix n) := ⊤
local instance (n : ℕ) : DiscreteMeasurableSpace (xiSharedClockPrefix n) := ⟨fun _ => trivial⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiSharedTaggedDriver (Ξ : Measure RankedMass) (κ : ℝ≥0) (n : ℕ) :
    Measure (XiSharedTaggedInput n) :=
  (poissonCommonClockLaw (xiHybridRate Ξ κ n)).prod
    (Measure.infinitePi (fun _ : ℕ =>
      (finiteRateTagLaw (fun i : xiSharedClockPrefix n => xiSharedClockRate Ξ κ i)).prod
        (xiGenerationColourLaw Ξ (xiPaintboxEventRate Ξ)⁻¹)))

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedTaggedDriver_probability (Ξ : Measure RankedMass) (κ : ℝ≥0) (n : ℕ)
    (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0) (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) :
    IsProbabilityMeasure (xiSharedTaggedDriver Ξ κ n) := by
  let _ := xiGenerationColourLaw_isProbabilityMeasure Ξ (xiPaintboxEventRate Ξ)⁻¹
    (xiPaintboxEventRate_inv_mul_intensity Ξ h₀ hfin).le
  let _ := finiteRateTagLaw_probability (fun i : xiSharedClockPrefix n => xiSharedClockRate Ξ κ i)
    (by rw [xiSharedClockPrefix_rate_sum Ξ κ n hfin]; exact xiHybridRate_pos Ξ κ n h₀ hfin)
  unfold xiSharedTaggedDriver
  infer_instance

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedTaggedDriver_map_colourStream (Ξ : Measure RankedMass) (κ : ℝ≥0) (n : ℕ)
    (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0) (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) :
    (xiSharedTaggedDriver Ξ κ n).map (fun u => (u.1, fun j => xiRenderVisibleClock (u.2 j))) =
      xiHybridGraphicalDriver Ξ κ n := by
  let r := xiHybridRate Ξ κ n
  let τ := finiteRateTagLaw (fun i : xiSharedClockPrefix n => xiSharedClockRate Ξ κ i)
  let ρ := xiGenerationColourLaw Ξ (xiPaintboxEventRate Ξ)⁻¹
  let f (z : ℕ → xiSharedClockPrefix n × (ℕ → ℕ)) (j : ℕ) := xiRenderVisibleClock (z j)
  let _ : IsProbabilityMeasure ρ := xiGenerationColourLaw_isProbabilityMeasure Ξ _
    (xiPaintboxEventRate_inv_mul_intensity Ξ h₀ hfin).le
  let _ : IsProbabilityMeasure τ := finiteRateTagLaw_probability _
    (by rw [xiSharedClockPrefix_rate_sum Ξ κ n hfin]; exact xiHybridRate_pos Ξ κ n h₀ hfin)
  have hF : Measurable (xiRenderVisibleClock (n := n)) := by
    apply measurable_from_prod_countable_right
    rintro ⟨(_ | ⟨a, b⟩), hi⟩
    · exact measurable_id
    · exact measurable_const
  have hf : Measurable f := Measurable.of_eval fun j => hF.comp (measurable_pi_apply j)
  change ((poissonCommonClockLaw r).prod (Measure.infinitePi (fun _ : ℕ => τ.prod ρ))).map
    (Prod.map id f) = _
  rw [← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id]
  unfold f
  rw [Measure.infinitePi_map_pi _ (fun _ => hF)]
  simp_rw [show (τ.prod ρ).map xiRenderVisibleClock = _ from
    xiRenderVisibleClock_map Ξ κ n h₀ hfin]
  rfl

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedTaggedDriver_hasFDD (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (κ : ℝ≥0) (n : ℕ) (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0)
    (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) {p₀ : RankedMass}
    (hzero : paintboxCollisionMass p₀ = 0) :
    (xiPartitionChain (α := Fin n) (Ξ + κ • Measure.dirac p₀)).HasFDD ⊥
      (xiSharedTaggedDriver Ξ κ n)
      (fun t u => xiGenerationPrefix n (fun j => xiRenderVisibleClock (u.2 j))
        (poissonClockRightContinuous u.1 t)) := by
  have h := xiHybridGraphicalDriver_hasFDD Ξ κ n h₀ hfin hzero
  let f (u : XiSharedTaggedInput n) := (u.1, fun j => xiRenderVisibleClock (u.2 j))
  have hF : Measurable (xiRenderVisibleClock (n := n)) := by
    apply measurable_from_prod_countable_right
    rintro ⟨(_ | ⟨a, b⟩), hi⟩
    · exact measurable_id
    · exact measurable_const
  have hf : Measurable f := measurable_fst.prodMk (Measurable.of_eval fun j =>
    hF.comp ((measurable_pi_apply j).comp measurable_snd))
  refine ⟨fun t => (h.measurable t).comp hf, ?_⟩
  intro k t ht
  let g (u : (ℝ≥0 → ℕ) × (ℕ → ℕ → ℕ)) (i : Fin k) :=
    xiGenerationPrefix n u.2 (poissonClockRightContinuous u.1 (t i))
  have hg : Measurable g := Measurable.of_eval fun i => h.measurable (t i)
  change (xiSharedTaggedDriver Ξ κ n).map (g ∘ f) = _
  rw [← Measure.map_map hg hf,
    show (xiSharedTaggedDriver Ξ κ n).map f = _ from
      xiSharedTaggedDriver_map_colourStream Ξ κ n h₀ hfin]
  exact h.map_fdd k t ht

end Rhone.Coalescent.ExchangeablePartition
