/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.Augmented.WordConvolution
public import Rhone.Coalescent.TwoTypeAncestry.PartitionWordLimit

/-! # Agreement of the conditional candidate endpoint and the fixed-word coupling -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeAugmented

open Finset MeasureTheory Rhone.Coalescent TwoTypeCapture TwoTypeLineageState

variable {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
  (hN : 0 < N) (w ρ ε : ℝ) (hw : 0 ≤ w)
  (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)

private theorem countAt_indexedJourney (v : ExcursionWord)
    (hv : ∀ i : Fin v.length, (v.2 i).val < N) :
    countAt (fun i : Fin v.length => ⟨(v.2 i).val, Nat.lt_succ_of_lt (hv i)⟩) =
      indexedJourney (N := N) v := by
  funext k
  cases k with
  | zero => rfl
  | succ k =>
    apply Fin.ext
    by_cases hk : k < v.length
    · have hk' : k < v.1 + 1 := hk
      simp only [countAt, dite_eq_left hk, dite_eq_left hk', indexedJourney,
        ExcursionWord.journey, ExcursionWord.trajectory]
      exact (min_eq_left (hv ⟨k, hk⟩).le).symm
    · have hk' : ¬k < v.1 + 1 := hk
      simp only [countAt, dite_eq_right hk, dite_eq_right hk', indexedJourney,
        ExcursionWord.journey, ExcursionWord.trajectory,
        min_eq_left (Nat.zero_le N)]
      rfl

theorem excursionWordEntry_eq_twoTypePartitionWordEntry
    (C : FinChain (Fin (N + 1))) (π σ : Finpartition (univ : Finset α)) (v : ExcursionWord)
    (hb : π.parts.card ≤ N)
    (hv : ∀ i : Fin v.length, (v.2 i).val < N)
    (hvalid : ∀ k ≤ v.length + 1, v.journey k ≤ N)
    (hpossible : ((chain hN w ρ ε hw hρ hε C).pathLaw (quiet π)).real
      (DiscreteProcess.shiftedCount (fun s => s.count.val) ⁻¹' v.event) ≠ 0) :
    DiscreteProcess.excursionWordEntry ((chain hN w ρ ε hw hρ hε C).pathLaw (quiet π))
      (fun s => s.count.val) (quiet σ) v =
      twoTypePartitionWordEntry N w ρ ε hw hρ hε π σ v := by
  let j (i : Fin v.length) : Fin (N + 1) := ⟨(v.2 i).val, Nat.lt_succ_of_lt (hv i)⟩
  let hpos (i : Fin v.length) : 0 < (j i).val := Nat.pos_of_ne_zero (v.2 i).property
  let e := excursionBlockIndex π
  let ν := fixedWordChoiceLaw N w ρ ε hw hρ hε (b := π.parts.card)
    (fun i => (v.2 i).val) hpos hv
  rw [excursionWordEntry_eq_countPrefixMass hN w ρ ε hw hρ hε C π σ v hvalid hpossible,
    ← countAt_indexedJourney v hv]
  change FinChain.countPrefixMass (conditionalKernel hN w ρ ε hw hρ hε)
    (countAt j) (quiet π) (v.1 + 2) (quiet σ) = _
  rw [← retainedFinal_mass hN w ρ ε hw hρ hε j hpos hv π e hb,
    twoTypePartitionWordEntry, dite_eq_left hv]
  have hm : ν.map transposeExcursion =
      (Measure.pi (positiveRowMeasure w ρ ε hw hρ hε j hpos hv π.parts.card)).prod
        (Measure.pi (fun _ : Fin π.parts.card => uniformParent N hN)) := by
    exact choiceLaw_map_transposeExcursion (m := v.1) (b := π.parts.card) hN
      (fun i => Nat.sub_pos_of_lt (hv i)) hpos
      (fun i => posteriorHigh (j i) hw hρ hε false)
      (fun i => posteriorHigh (j i) hw hρ hε true)
  rw [← hm, map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  change ν.real _ = ν.real _
  congr 1
  ext ω
  let k := countAt j (v.1 + 1)
  let u := retainedPrefix j hb (transposeExcursion ω).1 (v.1 + 1)
  let q := (transposeExcursion ω).2
  let x := stateOfRetained (quiet (N := N) π) e 0 (retainedFinal k u q)
  change x = quiet σ ↔ excursionOutputPartition π ω = σ
  have hp : x.partition = excursionOutputPartition π ω := by
    change (kerPartition fun i =>
      retainedFinal k u q (e (blockOf π i))) = excursionOutputPartition π ω
    unfold excursionOutputPartition excursionParentPartition
    apply finpartition_eq_of_mem_part_iff
    intro a c
    rw [mem_part_kerPartition, mem_part_kerPartition]
    have hf := retainedPrefix_forget j hb ω (v.1 + 1) le_rfl
    change (parentToNat ∘ u) = _ at hf
    rw [← hf, finalAssignment, finalAssignment,
      representative_parentToNat, representative_parentToNat]
    change (Sum.inl (q (representative u (e (blockOf π a)))) :
      ParentId (0 : Fin (N + 1))) =
        Sum.inl (q (representative u (e (blockOf π c)))) ↔
      (q (representative u (e (blockOf π a)))).val = (q (representative u (e (blockOf π c)))).val
    exact ⟨fun h => congrArg Fin.val (Sum.inl.inj h), fun h => congrArg Sum.inl (Fin.ext h)⟩
  have hx : x = quiet x.partition := eq_quiet_of_count_eq_zero x rfl
  constructor
  · intro h
    exact hp ▸ congrArg TwoTypeLineageState.partition h
  · intro h
    rw [hx, hp, h]

end Rhone.MarkovChain.TwoTypeAugmented
