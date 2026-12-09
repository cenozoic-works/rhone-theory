/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.PartitionGenerator
public import Rhone.Coalescent.KingmanRestriction

/-! # Sampling consistency of finite Xi paintbox generators -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Set Function Rhone.MarkovChain
open scoped ENNReal

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

/-- Source: schweinsberg2000, sec. 3, p. 11. -/
theorem xiBlockIndex_restrictAlong_eq_iff (f : α → β)
    (π : Finpartition (Finset.univ : Finset β)) (a b : α) :
    xiBlockIndex π (f a) = xiBlockIndex π (f b) ↔
      xiBlockIndex (Rhone.Coalescent.restrictAlong f π) a =
        xiBlockIndex (Rhone.Coalescent.restrictAlong f π) b := by
  rw [xiBlockIndex_eq_iff, xiBlockIndex_eq_iff,
    Rhone.Coalescent.part_restrictAlong, Rhone.Coalescent.part_restrictAlong]
  constructor
  · exact congrArg _
  · exact Rhone.Coalescent.part_eq_of_pullBlock_eq

/-- Source: schweinsberg2000, sec. 3, p. 11. -/
theorem xiBlockIndex_restrictAlong_perm (f : α → β)
    (π : Finpartition (Finset.univ : Finset β)) :
    ∃ τ : Equiv.Perm ℕ, ∀ a : α,
      τ (xiBlockIndex (Rhone.Coalescent.restrictAlong f π) a).val =
        (xiBlockIndex π (f a)).val := by
  classical
  let ρ := Rhone.Coalescent.restrictAlong f π
  let b := Fintype.card ρ.parts
  let a : Fin b → α := fun i => (xiBlockIndex_surjective ρ i).choose
  have ha (i : Fin b) : xiBlockIndex ρ (a i) = i := (xiBlockIndex_surjective ρ i).choose_spec
  let g : Fin b → ℕ := fun i => (xiBlockIndex π (f (a i))).val
  have hg : Injective g := by
    intro i j hij
    have hparts : xiBlockIndex π (f (a i)) = xiBlockIndex π (f (a j)) := Fin.ext hij
    have heq := (xiBlockIndex_restrictAlong_eq_iff f π (a i) (a j)).mp hparts
    exact (ha i).symm.trans (heq.trans (ha j))
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair (fun i : Fin b => i.val) g
    Fin.val_injective hg
  refine ⟨τ, ?_⟩
  intro x
  rw [hτ]
  apply congrArg Fin.val
  apply (xiBlockIndex_restrictAlong_eq_iff f π _ _).mpr
  exact (ha (xiBlockIndex ρ x))

/-- Source: schweinsberg2000, sec. 3, p. 11. -/
theorem xiCoagulate_part_eq_iff (π : Finpartition (Finset.univ : Finset β))
    (z : ℕ → ℕ) (a b : β) :
    (xiCoagulate π z).part a = (xiCoagulate π z).part b ↔
      xiColourTag (fun i => z i.val) (xiBlockIndex π a) =
        xiColourTag (fun i => z i.val) (xiBlockIndex π b) := by
  constructor
  · intro h
    apply (xiCoagulate_mem_part_iff π z a b).mp
    rw [h]
    exact (xiCoagulate π z).mem_part (Finset.mem_univ b)
  · intro h
    have hb := (xiCoagulate_mem_part_iff π z a b).mpr h
    exact ((xiCoagulate π z).mem_part_iff_part_eq_part
      (Finset.mem_univ b) (Finset.mem_univ a)).mp hb |>.symm

/-- Source: schweinsberg2000, sec. 3, p. 11. -/
theorem xiCoagulate_restrictAlong (f : α → β) (π : Finpartition (Finset.univ : Finset β))
    (τ : Equiv.Perm ℕ)
    (hτ : ∀ a : α, τ (xiBlockIndex (Rhone.Coalescent.restrictAlong f π) a).val =
      (xiBlockIndex π (f a)).val) (z : ℕ → ℕ) :
    Rhone.Coalescent.restrictAlong f (xiCoagulate π z) =
      xiCoagulate (Rhone.Coalescent.restrictAlong f π) (z ∘ τ) := by
  classical
  apply Rhone.Coalescent.eq_of_part_eq
  intro a
  ext b
  rw [Rhone.Coalescent.restrictAlong, Finpartition.mem_part_ofSetoid_iff_rel]
  change (xiCoagulate π z).part (f a) = (xiCoagulate π z).part (f b) ↔ _
  rw [xiCoagulate_part_eq_iff, xiCoagulate_mem_part_iff,
    xiColourTag_eq_iff, xiColourTag_eq_iff]
  simp only [Function.comp_apply, hτ, xiBlockIndex_restrictAlong_eq_iff f π a b]

/-- Source: schweinsberg2000, sec. 3, p. 11. -/
theorem xiPaintboxLaw_restrictAlong (p : RankedMass) (f : α → β)
    (π : Finpartition (Finset.univ : Finset β)) :
    (xiPaintboxLaw p π).map (Rhone.Coalescent.restrictAlong f) =
      xiPaintboxLaw p (Rhone.Coalescent.restrictAlong f π) := by
  obtain ⟨τ, hτ⟩ := xiBlockIndex_restrictAlong_perm f π
  have hf : Measurable (Rhone.Coalescent.restrictAlong f) := Measurable.of_discrete
  have hcol : Measurable (fun z : ℕ → ℕ => z ∘ τ) :=
    Measurable.of_eval (fun i => measurable_pi_apply (τ i))
  have hsame : Rhone.Coalescent.restrictAlong f ∘ xiCoagulate π =
      xiCoagulate (Rhone.Coalescent.restrictAlong f π) ∘ (fun z => z ∘ τ) :=
    funext (xiCoagulate_restrictAlong f π τ hτ)
  rw [xiPaintboxLaw, Measure.map_map hf (measurable_xiCoagulate π), hsame,
    ← Measure.map_map (measurable_xiCoagulate (Rhone.Coalescent.restrictAlong f π)) hcol]
  have hperm : (iidColourMeasure p.1).map (fun z : ℕ → ℕ => z ∘ τ) = iidColourMeasure p.1 :=
    iidColourMeasure_map_perm p.1 τ.symm
  rw [hperm]
  rfl

/-- Source: schweinsberg2000, sec. 3, p. 11. -/
theorem xiPaintboxLaw_fiber_toReal (p : RankedMass) (f : α → β)
    (π : Finpartition (Finset.univ : Finset β))
    (ρ : Finpartition (Finset.univ : Finset α)) :
    (∑ σ with Rhone.Coalescent.restrictAlong f σ = ρ, (xiPaintboxLaw p π {σ}).toReal) =
      (xiPaintboxLaw p (Rhone.Coalescent.restrictAlong f π) {ρ}).toReal := by
  classical
  have hsum : (∑ σ with Rhone.Coalescent.restrictAlong f σ = ρ, xiPaintboxLaw p π {σ}) =
      xiPaintboxLaw p π {σ | Rhone.Coalescent.restrictAlong f σ = ρ} := by
    simpa only [tsum_fintype, Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_filter] using
      (Measure.tsum_indicator_apply_singleton (xiPaintboxLaw p π)
        {σ | Rhone.Coalescent.restrictAlong f σ = ρ} (MeasurableSet.of_discrete))
  have hmap := congrArg (fun ν => ν {ρ}) (xiPaintboxLaw_restrictAlong p f π)
  rw [Measure.map_apply (Measurable.of_discrete) (measurableSet_singleton ρ)] at hmap
  rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), hsum]
  exact congrArg ENNReal.toReal hmap

/-- Source: schweinsberg2000, Thm 2, eq. (11); schweinsberg2000, sec. 3, p. 11. -/
theorem xiPaintboxChain_lumps_restrictAlong (p : RankedMass) (f : α → β) :
    (xiPaintboxChain (α := β) p).Lumps (Rhone.Coalescent.restrictAlong f)
      (xiPaintboxChain (α := α) p) := by
  classical
  intro π ρ
  change (∑ σ with Rhone.Coalescent.restrictAlong f σ = ρ, xiPaintboxQ p π σ) =
    xiPaintboxQ p (Rhone.Coalescent.restrictAlong f π) ρ
  by_cases hp : paintboxCollisionMass p = 0
  · simpa only [xiPaintboxQ, ite_eq_left hp] using
      (Rhone.Coalescent.partitionChain_lumps_restrictAlong f π ρ)
  · simp only [xiPaintboxQ, ite_eq_right hp]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, xiPaintboxLaw_fiber_toReal]
    have hdelta :
        (∑ σ with Rhone.Coalescent.restrictAlong f σ = ρ, if σ = π then (1 : ℝ) else 0) =
          if ρ = Rhone.Coalescent.restrictAlong f π then 1 else 0 := by
      by_cases h : Rhone.Coalescent.restrictAlong f π = ρ <;> simp [h, eq_comm]
    rw [hdelta]

/-- Source: schweinsberg2000, Thm 2, eq. (11); schweinsberg2000, sec. 3, p. 11. -/
theorem xiPartitionChain_lumps_restrictAlong (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (f : α → β) :
    (xiPartitionChain (α := β) Ξ).Lumps (Rhone.Coalescent.restrictAlong f)
      (xiPartitionChain (α := α) Ξ) := by
  classical
  intro π ρ
  change (∑ σ with Rhone.Coalescent.restrictAlong f σ = ρ,
    ∫ p, xiPaintboxQ p π σ ∂Ξ) = ∫ p, xiPaintboxQ p (Rhone.Coalescent.restrictAlong f π) ρ ∂Ξ
  rw [← integral_finsetSum _ (fun σ _ => integrable_xiPaintboxQ Ξ π σ)]
  exact integral_congr_ae (ae_of_all _ (fun p => xiPaintboxChain_lumps_restrictAlong p f π ρ))

end Rhone.Coalescent.ExchangeablePartition
