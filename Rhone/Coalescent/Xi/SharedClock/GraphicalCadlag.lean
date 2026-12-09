/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.SharedClock.MeshRightConst
public import Rhone.Coalescent.ExchangeablePartition.PartitionPrefixMetric

/-! # The actual path from shared graphical clocks is càdlàg -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter Finset Set Topology Rhone.MarkovChain
open scoped NNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedGraphicalPrefix_const_left (u : XiSharedClockInput) (n : ℕ) {t : ℝ≥0}
    (ht : 0 < t) : ∃ b < t, ∃ π, ∀ s ∈ Ioo b t, xiSharedGraphicalPrefix u n s = π := by
  classical
  choose a ha c hc using
    fun i : XiSharedClockIndex => poissonClockRightContinuous_const_left (u.1 i) ht
  let F := xiSharedClockPrefix n
  have hne : F.Nonempty := ⟨none, mem_insert_self ..⟩
  let b := F.sup' hne a
  have hb : b < t := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne a
    rw [show b = a i from hi]
    exact ha i
  obtain ⟨v, hv₁, hv₂⟩ := exists_between hb
  refine ⟨b, hb, xiSharedGraphicalPrefix u n v, fun s hst => ?_⟩
  have hcount (i : XiSharedClockIndex) (hi : i ∈ F) :
      poissonClockRightContinuous (u.1 i) s = poissonClockRightContinuous (u.1 i) v :=
    (hc i s ⟨(Finset.le_sup' a hi).trans_lt hst.1, hst.2⟩).trans
      (hc i v ⟨(Finset.le_sup' a hi).trans_lt hv₁, hv₂⟩).symm
  have he : xiSharedEventFinset u n s = xiSharedEventFinset u n v := by
    unfold xiSharedEventFinset
    ext e
    simp only [Finset.mem_biUnion]
    exact ⟨fun ⟨i, hi, he⟩ => ⟨i, hi, hcount i hi ▸ he⟩,
      fun ⟨i, hi, he⟩ => ⟨i, hi, (hcount i hi).symm ▸ he⟩⟩
  unfold xiSharedGraphicalPrefix xiSharedOrderedEvents
  rw [he]

private local instance sharedGraphicalPrefixTopology (n : ℕ) :
    TopologicalSpace (Setoid (Fin n)) := ⊥

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem isCadlag_xiSharedGraphicalPath (u : XiSharedClockInput) :
    IsCadlag (xiSharedGraphicalPath u) := by
  apply isCadlag_of_restrictInf
  intro n
  constructor
  · intro t
    obtain ⟨b, hb, hlocal⟩ := xiSharedGraphicalPrefix_const_right u n t
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT hb] with s hs
    rw [Function.comp_apply, Function.comp_apply, restrictInf_xiSharedGraphicalPath,
      restrictInf_xiSharedGraphicalPath, hlocal s ⟨hs.1.le, hs.2⟩]
  · intro t
    by_cases ht : 0 < t
    · obtain ⟨b, hb, π, hlocal⟩ := xiSharedGraphicalPrefix_const_left u n ht
      refine ⟨finpartitionSetoid π, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hb] with s hs
      rw [Function.comp_apply, restrictInf_xiSharedGraphicalPath, hlocal s hs]
    · have ht' : t = 0 := le_antisymm (le_of_not_gt ht) bot_le
      subst t
      refine ⟨restrictInf n (xiSharedGraphicalPath u 0), ?_⟩
      rw [show Iio (0 : ℝ≥0) = ∅ from Iio_eq_empty_iff.mpr (fun _ h => bot_le), nhdsWithin_empty]
      exact tendsto_bot

end Rhone.Coalescent.ExchangeablePartition
