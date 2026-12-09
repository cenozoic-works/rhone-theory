/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.PhysicalLineageStep
public import Rhone.MarkovChain.TwoTypeAncestry.StationaryRoster

/-! # One physical parent and child kernel for all adult type rosters -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain.TwoTypeAugmented

open MeasureTheory ProbabilityTheory Finset

variable {N : ℕ}

def rosterChildParameter (w : ℝ) (hw : 0 ≤ w) (ρ ε : unitInterval) (r : Fin N → Bool) :
    unitInterval :=
  ⟨highChildProb N w ρ ε (twoTypeRosterCount r),
    highChildProb_mem_Icc (twoTypeRosterCount_le r) hw ρ.property ε.property⟩

def physicalRosterPair (hN : 0 < N) (w : ℝ) (hw : 0 ≤ w) (ρ ε : unitInterval)
    (r : Fin N → Bool) : Measure (Fin N × Bool) :=
  if hj : 0 < twoTypeRosterCount r ∧ twoTypeRosterCount r < N then
    twoTypeRosterParentChildPair hj.1 hj.2 r rfl
      ⟨highParentFraction N w (twoTypeRosterCount r), highParentFraction_mem_Icc hj.2.le hw⟩ ρ ε
  else
    ((blockParentMeasure hN (twoTypeRosterCountIndex r) w ρ ε hw ρ.property ε.property false).map
      (rosterEnumeration r rfl)).prod
        (bernoulliMeasure true false (rosterChildParameter w hw ρ ε r))

instance (hN : 0 < N) (w : ℝ) (hw : 0 ≤ w) (ρ ε : unitInterval) (r : Fin N → Bool) :
    IsProbabilityMeasure (physicalRosterPair hN w hw ρ ε r) := by
  unfold physicalRosterPair
  split
  · infer_instance
  · let j := twoTypeRosterCountIndex r
    let μ := blockParentMeasure hN j w ρ ε hw ρ.property ε.property false
    let q := μ.map (rosterEnumeration r (show twoTypeRosterCount r = j.val from rfl))
    let _ : IsProbabilityMeasure μ := blockParentMeasure_probability hN j w ρ ε hw
      ρ.property ε.property false
    let ν := bernoulliMeasure true false (rosterChildParameter w hw ρ ε r)
    change IsProbabilityMeasure (q.prod ν)
    infer_instance

theorem physicalRosterPair_map_snd (hN : 0 < N) (w : ℝ) (hw : 0 ≤ w) (ρ ε : unitInterval)
    (r : Fin N → Bool) :
    (physicalRosterPair hN w hw ρ ε r).map Prod.snd =
      bernoulliMeasure true false (rosterChildParameter w hw ρ ε r) := by
  unfold physicalRosterPair
  split
  · exact twoTypeRosterParentChildPair_map_snd _ _ r rfl hw ρ ε
  · let j := twoTypeRosterCountIndex r
    let μ := blockParentMeasure hN j w ρ ε hw ρ.property ε.property false
    let q := μ.map (rosterEnumeration r (show twoTypeRosterCount r = j.val from rfl))
    let _ : IsProbabilityMeasure μ := blockParentMeasure_probability hN j w ρ ε hw
      ρ.property ε.property false
    let ν := bernoulliMeasure true false (rosterChildParameter w hw ρ ε r)
    change (q.prod ν).map Prod.snd = ν
    rw [Measure.map_snd_prod, measure_univ, one_smul]

theorem physicalRosterArray_map_child (hN : 0 < N) (w : ℝ) (hw : 0 ≤ w) (ρ ε : unitInterval)
    (r : Fin N → Bool) :
    (independentParentChildArrays (fun _ : Fin N => physicalRosterPair hN w hw ρ ε r)).map
        Prod.snd = twoTypeRosterRow N w hw ρ ε r := by
  let μ := physicalRosterPair hN w hw ρ ε r
  let f := fun z : Fin N → Fin N × Bool => ((fun i => (z i).1), (fun i => (z i).2))
  have hf : Measurable f := measurable_of_countable _
  change ((Measure.pi (fun _ : Fin N => μ)).map f).map Prod.snd = _
  rw [Measure.map_map measurable_snd hf]
  change (Measure.pi (fun _ : Fin N => μ)).map (fun z i => (z i).2) = _
  rw [Measure.pi_map_pi (f := fun _ => Prod.snd) (fun _ => measurable_snd.aemeasurable)]
  have he : μ.map Prod.snd = bernoulliMeasure true false (rosterChildParameter w hw ρ ε r) :=
    physicalRosterPair_map_snd hN w hw ρ ε r
  simp only [he]
  rfl

theorem conditional_physicalRosterStep (hN : 0 < N) {α : Type*} [Fintype α] [DecidableEq α]
    (x : TwoTypeLineageState N α) (r c : Fin N → Bool)
    (e : {B // B ∈ x.partition.parts} ↪ Fin N)
    (he : ∀ B, c (e B) = decide (B.val ∈ x.highBlocks))
    {w : ℝ} (hw : 0 ≤ w) (ρ ε : unitInterval)
    (hobs : ∀ i : Fin N, 0 < if c i then highChildProb N w ρ ε (twoTypeRosterCount r)
      else 1 - highChildProb N w ρ ε (twoTypeRosterCount r)) :
    let j := twoTypeRosterCountIndex r
    (ProbabilityTheory.cond
      (independentParentChildArrays (fun _ : Fin N => physicalRosterPair hN w hw ρ ε r))
      (Prod.snd ⁻¹' {c})).map (fun z => assignmentOutput j x
        (fun B => (rosterEnumeration r rfl).symm (z.1 (e B)))) =
      conditionalRow hN w ρ ε hw ρ.property ε.property j x := by
  dsimp
  let j := twoTypeRosterCountIndex r
  by_cases hi : 0 < twoTypeRosterCount r ∧ twoTypeRosterCount r < N
  · simp only [physicalRosterPair, dite_eq_left hi]
    exact conditional_physicalStep_interior hN j hi.1 hi.2 x r c rfl e he hw ρ ε hobs
  · simp only [physicalRosterPair, dite_eq_right hi]
    have hj : j.val = 0 ∨ j.val = N := by
      change twoTypeRosterCount r = 0 ∨ twoTypeRosterCount r = N
      have := twoTypeRosterCount_le r
      omega
    apply conditional_physicalStep_endpoint hN j hj x r c rfl e hw ρ ε
    intro i
    have hh := hobs i
    let p := rosterChildParameter w hw ρ ε r
    have hcoe (q : unitInterval) : ENNReal.ofReal (q : ℝ) = (unitInterval.toNNReal q : ENNReal) :=
      ENNReal.ofReal_eq_coe_nnreal q.property.1
    change bernoulliMeasure true false p {c i} ≠ 0
    cases hb : c i with
    | true =>
      rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) (by simp)
        (by simp), ← hcoe]
      exact (ENNReal.ofReal_pos.mpr (by simpa [p, rosterChildParameter, hb] using hh)).ne'
    | false =>
      rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp)
        (by simp), ← hcoe]
      exact (ENNReal.ofReal_pos.mpr (by simpa [p, rosterChildParameter, hb,
        unitInterval.coe_symm_eq] using hh)).ne'

end Rhone.MarkovChain.TwoTypeAugmented
