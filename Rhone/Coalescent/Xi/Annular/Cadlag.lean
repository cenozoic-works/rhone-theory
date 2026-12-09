/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Annular.Coherence
public import Rhone.Coalescent.ExchangeablePartition.PartitionPrefixMetric

/-! # Càdlàg paths from the annular graphical source -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter Finset MeasureTheory Rhone.MarkovChain Set Topology
open scoped NNReal

private def annularPrefixClock (u : XiAnnularGraphicalInput) (M n : ℕ) :
    Fin M ⊕ xiSharedClockPrefix n → ℝ≥0 → ℕ
  | .inl m => (u.1 m.val).1
  | .inr i => (xiAnnularBinaryInput u).1 i.val

private theorem annularPrefixClock_eq_imp_prefix_eq (u : XiAnnularGraphicalInput) (M n : ℕ)
    (s t : ℝ≥0)
    (hc : ∀ i, poissonClockRightContinuous (annularPrefixClock u M n i) s =
      poissonClockRightContinuous (annularPrefixClock u M n i) t) :
    xiTruncatedAnnularGraphicalPrefix u n M s = xiTruncatedAnnularGraphicalPrefix u n M t := by
  classical
  have he : xiAnnularGraphicalEvents u n s (xiTruncatedAnnularEffectiveMarkFinset u.1 n M s) =
      xiAnnularGraphicalEvents u n t (xiTruncatedAnnularEffectiveMarkFinset u.1 n M t) := by
    unfold xiAnnularGraphicalEvents
    congr 1
    · unfold xiTruncatedAnnularEffectiveMarkFinset
      refine Finset.biUnion_congr rfl fun i hi => ?_
      rw [show poissonClockRightContinuous (u.1 i).1 s =
        poissonClockRightContinuous (u.1 i).1 t from hc (.inl ⟨i, mem_range.mp hi⟩)]
    · congr 1
      unfold xiSharedEventFinset
      refine Finset.biUnion_congr rfl fun i hi => ?_
      rw [show poissonClockRightContinuous ((xiAnnularBinaryInput u).1 i) s =
        poissonClockRightContinuous ((xiAnnularBinaryInput u).1 i) t from hc (.inr ⟨i, hi⟩)]
  unfold xiTruncatedAnnularGraphicalPrefix xiAnnularGraphicalReadPrefix
  rw [he]

private theorem finiteClocks_const_right {I : Type*} [Finite I] [Nonempty I]
    (f : I → ℝ≥0 → ℕ) (t : ℝ≥0) :
    ∃ b > t, ∀ s ∈ Ico t b, ∀ i,
      poissonClockRightContinuous (f i) s = poissonClockRightContinuous (f i) t := by
  classical
  let _ := Fintype.ofFinite I
  choose a ha hlocal using fun i => poissonClockRightContinuous_const_right (f i) t
  let b := univ.inf' univ_nonempty a
  have hb : t < b := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := I)) a
    rw [show b = a i from hi]
    exact ha i
  exact ⟨b, hb, fun s hs i => hlocal i s
    ⟨hs.1, hs.2.trans_le (Finset.inf'_le a (Finset.mem_univ i))⟩⟩

private theorem finiteClocks_const_left {I : Type*} [Finite I] [Nonempty I]
    (f : I → ℝ≥0 → ℕ) {t : ℝ≥0} (ht : 0 < t) :
    ∃ b < t, ∃ v ∈ Ioo b t, ∀ s ∈ Ioo b t, ∀ i,
      poissonClockRightContinuous (f i) s = poissonClockRightContinuous (f i) v := by
  classical
  let _ := Fintype.ofFinite I
  choose a ha c hlocal using fun i => poissonClockRightContinuous_const_left (f i) ht
  let b := univ.sup' univ_nonempty a
  have hb : b < t := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := I)) a
    rw [show b = a i from hi]
    exact ha i
  obtain ⟨v, h₁, h₂⟩ := exists_between hb
  refine ⟨b, hb, v, ⟨h₁, h₂⟩, fun s hs i => ?_⟩
  have hi : a i ≤ b := Finset.le_sup' a (Finset.mem_univ i)
  exact (hlocal i s ⟨hi.trans_lt hs.1, hs.2⟩).trans
    (hlocal i v ⟨hi.trans_lt h₁, h₂⟩).symm

private instance annularPrefixClock_nonempty (M n : ℕ) :
    Nonempty (Fin M ⊕ xiSharedClockPrefix n) :=
  ⟨Sum.inr ⟨none, mem_insert_self ..⟩⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiTruncatedAnnularGraphicalPrefix_const_right (u : XiAnnularGraphicalInput)
    (n M : ℕ) (t : ℝ≥0) :
    ∃ b > t, ∀ s ∈ Ico t b,
      xiTruncatedAnnularGraphicalPrefix u n M s = xiTruncatedAnnularGraphicalPrefix u n M t := by
  obtain ⟨b, hb, hs⟩ := finiteClocks_const_right (annularPrefixClock u M n) t
  exact ⟨b, hb, fun s h => annularPrefixClock_eq_imp_prefix_eq u M n s t (hs s h)⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiTruncatedAnnularGraphicalPrefix_const_left (u : XiAnnularGraphicalInput)
    (n M : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    ∃ b < t, ∃ π, ∀ s ∈ Ioo b t, xiTruncatedAnnularGraphicalPrefix u n M s = π := by
  obtain ⟨b, hb, v, _, hs⟩ := finiteClocks_const_left (annularPrefixClock u M n) ht
  exact ⟨b, hb, xiTruncatedAnnularGraphicalPrefix u n M v, fun s h =>
    annularPrefixClock_eq_imp_prefix_eq u M n s v (hs s h)⟩

local instance (n : ℕ) : TopologicalSpace (Setoid (Fin n)) := ⊥

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem isCadlag_xiAnnularGraphicalPath_of_finite (u : XiAnnularGraphicalInput)
    (hfin : ∀ (n : ℕ) (t : ℝ≥0), (xiAnnularEffectiveMarkIds u.1 n t).Finite) :
    IsCadlag (xiAnnularGraphicalPath u) := by
  apply isCadlag_of_restrictInf
  intro n
  constructor
  · intro t
    obtain ⟨M, hM⟩ := xiTruncatedAnnularGraphicalPrefix_eventually_eq u n (hfin n (t + 1))
    obtain ⟨b, hb, hs⟩ := xiTruncatedAnnularGraphicalPrefix_const_right u n M t
    have hmin : t < min b (t + 1) := lt_min hb (lt_add_one t)
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT hmin] with s h
    have hsT := h.2.le.trans (min_le_right b (t + 1))
    rw [Function.comp_apply, Function.comp_apply, restrictInf_xiAnnularGraphicalPath u n s
      (fun m => hfin m s), restrictInf_xiAnnularGraphicalPath u n t (fun m => hfin m t),
      ← hM M le_rfl s hsT, ← hM M le_rfl t (le_add_right le_rfl)]
    rw [hs s ⟨h.1.le, h.2.trans_le (min_le_left b (t + 1))⟩]
  · intro t
    by_cases ht : 0 < t
    · obtain ⟨M, hM⟩ := xiTruncatedAnnularGraphicalPrefix_eventually_eq u n (hfin n t)
      obtain ⟨b, hb, π, hs⟩ := xiTruncatedAnnularGraphicalPrefix_const_left u n M ht
      refine ⟨finpartitionSetoid π, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hb] with s h
      rw [Function.comp_apply, restrictInf_xiAnnularGraphicalPath u n s (fun m => hfin m s),
        ← hM M le_rfl s h.2.le, hs s h]
    · have ht' : t = 0 := le_antisymm (le_of_not_gt ht) bot_le
      subst t
      refine ⟨restrictInf n (xiAnnularGraphicalPath u 0), ?_⟩
      rw [show Iio (0 : ℝ≥0) = ∅ from Iio_eq_empty_iff.mpr (fun _ h => bot_le), nhdsWithin_empty]
      exact tendsto_bot

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalInputLaw_ae_cadlag (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (κ : ℝ≥0) :
    ∀ᵐ u ∂xiAnnularGraphicalInputLaw Ξ κ, IsCadlag (xiAnnularGraphicalPath u) := by
  filter_upwards [xiAnnularGraphicalInputLaw_ae_restrict Ξ κ] with u hu
  exact isCadlag_xiAnnularGraphicalPath_of_finite u fun n t => (hu n t).1

end Rhone.Coalescent.ExchangeablePartition
