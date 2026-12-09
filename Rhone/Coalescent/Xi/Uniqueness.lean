/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.MarkedPair
public import Rhone.Coalescent.ExchangeablePartition.RankedPaintboxRecovery
public import Rhone.Coalescent.ExchangeablePartition.FinitePartitionLimit

/-! # Uniqueness of the measure of an Xi-coalescent -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory Rhone.Combinatorics
open scoped ExchangeablePartition ENNReal

noncomputable section

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

private theorem measure_eq_of_map_restrictInf (μ ν : Measure EInf)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n, μ.map (restrictInf n) = ν.map (restrictInf n)) : μ = ν := by
  classical
  have he : Measurable encode := fun s hs => ⟨s, hs, rfl⟩
  let P (I : Finset (ℕ × ℕ)) : Measure (I → Bool) := (μ.map encode).map I.restrict
  let : ∀ I, IsFiniteMeasure (P I) := fun _ => Measure.isFiniteMeasure_map _ _
  have hμ : IsProjectiveLimit (μ.map encode) P := fun _ => rfl
  have hν : IsProjectiveLimit (ν.map encode) P := by
    intro I
    let n : ℕ := I.sup fun p => max p.1 p.2 + 1
    have hb (p : I) : max p.val.1 p.val.2 < n :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_sup (f := fun p => max p.1 p.2 + 1) p.2)
    let f (R : Setoid (Fin n)) (p : I) : Bool :=
      decide (R.r ⟨p.val.1, lt_of_le_of_lt (le_max_left _ _) (hb p)⟩
        ⟨p.val.2, lt_of_le_of_lt (le_max_right _ _) (hb p)⟩)
    have hf : Measurable f := by
      let : DiscreteMeasurableSpace (Setoid (Fin n)) :=
        ⟨fun _ => MeasurableSpace.measurableSet_top⟩
      exact Measurable.of_discrete
    have hcomp : I.restrict ∘ encode = f ∘ restrictInf n := rfl
    have hr : Measurable (I.restrict : (ℕ × ℕ → Bool) → I → Bool) :=
      measurable_pi_iff.mpr fun p => measurable_pi_apply p.val
    dsimp only [P]
    rw [Measure.map_map hr he, Measure.map_map hr he, hcomp,
      ← Measure.map_map hf (measurable_restrictInf n),
      ← Measure.map_map hf (measurable_restrictInf n), h n]
  have hh := hμ.unique hν
  ext A hA
  obtain ⟨s, hs, rfl⟩ := hA
  rw [← Measure.map_apply he hs, ← Measure.map_apply he hs, hh]

private theorem rankedPaintboxMixture_isFiniteMeasure (Ξ : Measure RankedMass)
    [IsFiniteMeasure Ξ] : IsFiniteMeasure (rankedPaintboxMixture Ξ) := by
  constructor
  rw [rankedPaintboxMixture_apply Ξ _ MeasurableSet.univ]
  simp

private theorem rankedPaintboxMixture_map_coagulate_real (Ξ : Measure RankedMass)
    {α : Type*} [Fintype α] [DecidableEq α] (π q : Finpartition (univ : Finset α)) :
    ((rankedPaintboxMixture Ξ).map (xiCoagulatePartition π)).real {q} =
      ∫ p, (xiPaintboxLaw p π {q}).toReal ∂Ξ := by
  have hA := (measurable_xiCoagulatePartition π) (measurableSet_singleton q)
  rw [measureReal_def, Measure.map_apply (measurable_xiCoagulatePartition π)
    (measurableSet_singleton q), rankedPaintboxMixture_apply Ξ _ hA]
  have hmeas : AEMeasurable
      (fun p : RankedMass => paintboxLaw p.1 (xiCoagulatePartition π ⁻¹' {q})) Ξ :=
    ((Measure.measurable_coe hA).comp measurable_rankedPaintboxLaw).aemeasurable
  rw [← integral_toReal hmeas (ae_of_all _ fun p => measure_lt_top _ _)]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  change (paintboxLaw p.1 (xiCoagulatePartition π ⁻¹' {q})).toReal =
    (xiPaintboxLaw p π {q}).toReal
  rw [xiPaintboxLaw_eq_rankedPaintbox_map,
    Measure.map_apply (measurable_xiCoagulatePartition π) (measurableSet_singleton q)]
  rfl

private theorem recover_prefix_from_coagulate {μ ν : Measure EInf} (n : ℕ)
    (h : μ.map (xiCoagulatePartition (⊥ : Finpartition (univ : Finset (Fin n)))) =
      ν.map (xiCoagulatePartition (⊥ : Finpartition (univ : Finset (Fin n))))) :
    μ.map (restrictInf n) = ν.map (restrictInf n) := by
  classical
  let π : Finpartition (univ : Finset (Fin n)) := ⊥
  have hi : Function.Injective (xiBlockIndex π) := by
    intro a b he
    simpa only [π, part_bot, singleton_inj] using (xiBlockIndex_eq_iff π a b).mp he
  let e₀ := Equiv.ofBijective (xiBlockIndex π) ⟨hi, xiBlockIndex_surjective π⟩
  have hc : Fintype.card π.parts = n := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr e₀).symm
  let e := e₀.trans (finCongr hc)
  let recover (σ : Finpartition (univ : Finset (Fin n))) : Setoid (Fin n) :=
    Setoid.comap e.symm (finpartitionSetoid σ)
  have he (i : Fin n) : (e i).val = (xiBlockIndex π i).val := rfl
  have hcompose : recover ∘ xiCoagulatePartition π = restrictInf n := by
    funext R
    apply Setoid.ext
    intro i j
    change (xiCoagulatePartition π R).part (e.symm i) =
      (xiCoagulatePartition π R).part (e.symm j) ↔ R.r i j
    rw [← mem_part_iff_part_eq, xiCoagulatePartition, Finpartition.mem_part_ofSetoid_iff_rel]
    change R.r (xiBlockIndex π (e.symm j)).val (xiBlockIndex π (e.symm i)).val ↔ R.r i j
    rw [← he, ← he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ⟨R.symm, R.symm⟩
  have hr : Measurable recover := Measurable.of_discrete
  have hm := congrArg (fun P : Measure (Finpartition (univ : Finset (Fin n))) =>
    P.map recover) h
  change (μ.map (xiCoagulatePartition π)).map recover =
    (ν.map (xiCoagulatePartition π)).map recover at hm
  rwa [Measure.map_map hr (measurable_xiCoagulatePartition π),
    Measure.map_map hr (measurable_xiCoagulatePartition π), hcompose] at hm

/-- Source: schweinsberg2000, Prop. 4, Prop. 6, pp. 20--22. -/
theorem xiPartitionChain_measure_injective (Ξ Ξ' : Measure RankedMass)
    [IsFiniteMeasure Ξ] [IsFiniteMeasure Ξ']
    (hQ : ∀ n : ℕ,
      (xiPartitionChain (α := Fin 2 ⊕ Fin n) Ξ).Q =
        (xiPartitionChain (α := Fin 2 ⊕ Fin n) Ξ').Q) : Ξ = Ξ' := by
  let : IsFiniteMeasure (rankedPaintboxMixture Ξ) := rankedPaintboxMixture_isFiniteMeasure Ξ
  let : IsFiniteMeasure (rankedPaintboxMixture Ξ') := rankedPaintboxMixture_isFiniteMeasure Ξ'
  apply rankedPaintboxMixture_injective
  apply measure_eq_of_map_restrictInf
  intro n
  apply recover_prefix_from_coagulate
  apply MeasureTheory.ext_iff_measureReal_singleton.mpr
  intro q
  rw [rankedPaintboxMixture_map_coagulate_real, rankedPaintboxMixture_map_coagulate_real,
    ← xiPartitionChain_markedPair_sum, ← xiPartitionChain_markedPair_sum, hQ n]

/-- Source: schweinsberg2000, Thm. 2, eq. (11). -/
theorem xiPartitionChain_Q_restrictAlong_equiv (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (π σ : Finpartition (univ : Finset β)) :
    (xiPartitionChain (α := β) Ξ).Q π σ =
      (xiPartitionChain (α := α) Ξ).Q (restrictAlong e π) (restrictAlong e σ) := by
  classical
  have h := xiPartitionChain_lumps_restrictAlong Ξ e π (restrictAlong e σ)
  change (∑ y with restrictAlong e y = restrictAlong e σ,
    (xiPartitionChain (α := β) Ξ).Q π y) = _ at h
  have hs : (univ.filter fun y : Finpartition (univ : Finset β) =>
      restrictAlong e y = restrictAlong e σ) = {σ} := by
    ext y
    simp [(restrictAlong_equiv_injective e).eq_iff]
  rwa [hs, sum_singleton] at h

/-- Source: schweinsberg2000, Prop. 4, Prop. 6, pp. 20--22. -/
theorem xiPartitionChain_measure_injective_of_fin (Ξ Ξ' : Measure RankedMass)
    [IsFiniteMeasure Ξ] [IsFiniteMeasure Ξ']
    (hQ : ∀ n : ℕ, (xiPartitionChain (α := Fin n) Ξ).Q =
      (xiPartitionChain (α := Fin n) Ξ').Q) : Ξ = Ξ' := by
  apply xiPartitionChain_measure_injective Ξ Ξ'
  intro n
  let e : Fin (2 + n) ≃ Fin 2 ⊕ Fin n := finSumFinEquiv.symm
  funext π σ
  rw [xiPartitionChain_Q_restrictAlong_equiv Ξ e, hQ (2 + n),
    ← xiPartitionChain_Q_restrictAlong_equiv Ξ' e]

end

end Rhone.Coalescent.ExchangeablePartition
