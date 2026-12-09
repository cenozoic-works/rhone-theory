/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Annular.CoupledPrefix

/-! # Projective restrictions of shared annular paintbox paths -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter Finset MeasureTheory
open scoped NNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiEffectivePaintMark_mono : Monotone xiEffectivePaintMark := by
  intro m n h z hz he
  have h1 := xiLeastCoagulate_restrictAlong h (⊥ : XiPrefixState n) z
  rw [he, restrictAlong_bot (Fin.castLE_injective h)] at h1
  exact hz h1.symm

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiAnnularEventVisible (u : XiAnnularGraphicalInput) (n : ℕ) :
    XiAnnularGraphicalEvent → Prop
  | .inl e => (u.1 e.1).2 e.2 ∈ xiEffectivePaintMark n
  | .inr e => e.1.isSome ∧ xiSharedEventVisible n e

private theorem mem_binaryGraphicalEvents (u : XiAnnularGraphicalInput) (n : ℕ)
    (t : ℝ≥0) (e : XiSharedEvent) :
    e ∈ (xiSharedEventFinset (xiAnnularBinaryInput u) n t).filter (fun e => e.1.isSome) ↔
    xiAnnularEventVisible u n (.inr e) ∧
      e.2 < poissonClockRightContinuous ((xiAnnularBinaryInput u).1 e.1) t := by
  have hvisible : e.1 ∈ xiSharedClockPrefix n ↔ xiSharedEventVisible n e := by
    rcases e with ⟨(_ | ⟨a, b⟩), k⟩
    · simp [xiSharedClockPrefix, xiSharedEventVisible]
    · simp only [xiSharedClockPrefix, xiSharedEventVisible, mem_insert, reduceCtorEq, false_or,
        mem_image, Option.some.injEq, Prod.mk.injEq, xiBinaryPairs, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨p, hp, ha, hb⟩
        exact ⟨by simpa only [← ha, ← hb] using (Fin.lt_def.mp hp), hb ▸ p.2.isLt⟩
      · rintro ⟨hab, hb⟩
        exact ⟨(⟨a, hab.trans hb⟩, ⟨b, hb⟩), hab, rfl, rfl⟩
  have he : e ∈ xiSharedEventFinset (xiAnnularBinaryInput u) n t ↔
      xiSharedEventVisible n e ∧
      e.2 < poissonClockRightContinuous ((xiAnnularBinaryInput u).1 e.1) t := by
    simp only [xiSharedEventFinset, mem_biUnion, mem_image, mem_range, ← hvisible]
    constructor
    · rintro ⟨i, hi, k, hk, he⟩
      rw [← he]
      exact ⟨hi, hk⟩
    · rintro ⟨hi, hk⟩
      exact ⟨e.1, hi, e.2, hk, rfl⟩
  simp only [mem_filter, he, xiAnnularEventVisible]
  tauto

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem mem_truncatedAnnularGraphicalEvents (u : XiAnnularGraphicalInput)
    (n M : ℕ) (t : ℝ≥0) (e : XiAnnularGraphicalEvent) :
    e ∈ xiAnnularGraphicalEvents u n t (xiTruncatedAnnularEffectiveMarkFinset u.1 n M t) ↔
    xiAnnularEventVisible u n e ∧
      match e with
      | .inl a => a.1 < M ∧ a.2 < poissonClockRightContinuous (u.1 a.1).1 t
      | .inr a => a.2 < poissonClockRightContinuous ((xiAnnularBinaryInput u).1 a.1) t := by
  cases e with
  | inl a =>
    rcases a with ⟨m, k⟩
    classical
    simp [xiAnnularGraphicalEvents, xiTruncatedAnnularEffectiveMarkFinset, xiAnnularEventVisible,
      and_left_comm, and_comm, and_assoc]
  | inr a =>
    rw [xiAnnularGraphicalEvents, Finset.inr_mem_disjSum, mem_binaryGraphicalEvents]

private theorem xiAnnularEventVisible_mono (u : XiAnnularGraphicalInput) {m n : ℕ} (h : m ≤ n)
    (e : XiAnnularGraphicalEvent) : xiAnnularEventVisible u m e → xiAnnularEventVisible u n e := by
  rcases e with a | ⟨(_ | ⟨i, j⟩), k⟩
  · exact fun ha => xiEffectivePaintMark_mono h ha
  · exact fun ha => ha
  · exact fun ha => ⟨ha.1, ha.2.1, ha.2.2.trans_le h⟩

private theorem coagulate_eq_self_of_not_xiAnnularEventVisible (u : XiAnnularGraphicalInput)
    {m n : ℕ} (π : XiPrefixState m) (e : XiAnnularGraphicalEvent)
    (hn : xiAnnularEventVisible u n e) (hm : ¬xiAnnularEventVisible u m e) :
    xiLeastCoagulate π (xiAnnularGraphicalColour u e) = π := by
  rcases e with p | ⟨(_ | ⟨a, b⟩), k⟩
  · exact xiLeastCoagulate_eq_self_of_notMem_effectivePaintMark π hm
  · simp [xiAnnularEventVisible] at hn
  · exact xiBinaryCoagulate_eq_self_of_outside π a b
      (le_of_not_gt fun h => hm ⟨rfl, hn.2.1, h⟩)

private theorem fold_coagulate_restrict (u : XiAnnularGraphicalInput) {m n : ℕ} (h : m ≤ n)
    (l : List XiAnnularGraphicalEvent) (π : XiPrefixState n) :
    restrictAlong (Fin.castLE h)
        (l.foldl (fun q e => xiLeastCoagulate q (xiAnnularGraphicalColour u e)) π) =
      l.foldl (fun q e => xiLeastCoagulate q (xiAnnularGraphicalColour u e))
        (restrictAlong (Fin.castLE h) π) := by
  induction l generalizing π with
  | nil => rfl
  | cons e l ih =>
    simp only [List.foldl_cons, ih, xiLeastCoagulate_restrictAlong]

private theorem fold_coagulate_filter (u : XiAnnularGraphicalInput) {m n : ℕ}
    (l : List XiAnnularGraphicalEvent) (π : XiPrefixState m)
    (h : ∀ e ∈ l, xiAnnularEventVisible u n e) :
    l.foldl (fun q e => xiLeastCoagulate q (xiAnnularGraphicalColour u e)) π =
      (l.filter (fun e => @decide (xiAnnularEventVisible u m e) (Classical.propDecidable _))).foldl
        (fun q e => xiLeastCoagulate q (xiAnnularGraphicalColour u e)) π := by
  classical
  induction l generalizing π with
  | nil => rfl
  | cons e l ih =>
    have hl : ∀ a ∈ l, xiAnnularEventVisible u n a :=
      fun a ha => h a (List.mem_cons_of_mem e ha)
    rw [List.foldl_cons]
    by_cases he : xiAnnularEventVisible u m e
    · simpa only [List.filter_cons, decide_eq_true he, ↓reduceIte, List.foldl_cons] using ih _ hl
    · simp only [List.filter_cons, decide_eq_false_iff_not.mpr he, Bool.false_eq_true, ↓reduceIte,
        coagulate_eq_self_of_not_xiAnnularEventVisible u π e (h e List.mem_cons_self) he]
      exact ih π hl

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiTruncatedAnnularGraphicalPrefix_restrictAlong (u : XiAnnularGraphicalInput)
    {m n : ℕ} (hmn : m ≤ n) (M : ℕ) (t : ℝ≥0) :
    restrictAlong (Fin.castLE hmn) (xiTruncatedAnnularGraphicalPrefix u n M t) =
      xiTruncatedAnnularGraphicalPrefix u m M t := by
  classical
  let S (k : ℕ) := xiAnnularGraphicalEvents u k t (xiTruncatedAnnularEffectiveMarkFinset u.1 k M t)
  let r := xiAnnularGraphicalEventLE u
  let l := (S n).sort r
  let f (e : XiAnnularGraphicalEvent) : Bool := decide (xiAnnularEventVisible u m e)
  have hsort : (S m).sort r = l.filter f := by
    have hs : (l.filter f).toFinset = S m := by
      rw [List.toFinset_filter, show l.toFinset = S n from Finset.sort_toFinset _ _]
      ext e
      simp only [Finset.mem_filter, f, decide_eq_true_eq, S, mem_truncatedAnnularGraphicalEvents]
      exact ⟨fun h => ⟨h.2, h.1.2⟩,
        fun h => ⟨⟨xiAnnularEventVisible_mono u hmn e h.1, h.2⟩, h.1⟩⟩
    rw [← hs]
    exact (List.toFinset_sort _ ((Finset.sort_nodup _ _).filter _)).mpr
      ((Finset.pairwise_sort _ _).filter _)
  change restrictAlong (Fin.castLE hmn) (l.foldl _ ⊥) = ((S m).sort r).foldl _ ⊥
  rw [fold_coagulate_restrict u hmn, restrictAlong_bot (Fin.castLE_injective hmn), hsort]
  apply fold_coagulate_filter u (n := n)
  intro e he
  exact ((mem_truncatedAnnularGraphicalEvents u n M t e).mp
    ((Finset.mem_sort r).mp he)).1

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalPrefix_restrictAlong (u : XiAnnularGraphicalInput)
    {m n : ℕ} (hmn : m ≤ n) (t : ℝ≥0)
    (hfin : (xiAnnularEffectiveMarkIds u.1 n t).Finite) :
    restrictAlong (Fin.castLE hmn) (xiAnnularGraphicalPrefix u n t) =
      xiAnnularGraphicalPrefix u m t := by
  have hfin' : (xiAnnularEffectiveMarkIds u.1 m t).Finite :=
    hfin.subset fun e he => ⟨he.1, xiEffectivePaintMark_mono hmn he.2⟩
  obtain ⟨A, hA⟩ := xiTruncatedAnnularGraphicalPrefix_eventually_eq u n hfin
  obtain ⟨B, hB⟩ := xiTruncatedAnnularGraphicalPrefix_eventually_eq u m hfin'
  rw [← hA (max A B) (le_max_left _ _) t le_rfl, ← hB (max A B) (le_max_right _ _) t le_rfl]
  exact xiTruncatedAnnularGraphicalPrefix_restrictAlong u hmn _ t

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
@[instance_reducible]
def xiAnnularGraphicalPath (u : XiAnnularGraphicalInput) (t : ℝ≥0) : EInf :=
  infinitePartitionOfObservations (fun n => xiAnnularGraphicalPrefix u n t)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem restrictInf_xiAnnularGraphicalPath (u : XiAnnularGraphicalInput) (n : ℕ)
    (t : ℝ≥0) (hfin : ∀ m, (xiAnnularEffectiveMarkIds u.1 m t).Finite) :
    restrictInf n (xiAnnularGraphicalPath u t) =
      finpartitionSetoid (xiAnnularGraphicalPrefix u n t) :=
  infinitePartitionOfObservations_restrict _ (fun m => by
    rw [restrictLast_eq_restrictAlong]
    exact xiAnnularGraphicalPrefix_restrictAlong u (Nat.le_succ m) t (hfin (m + 1))) n

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalInputLaw_ae_restrict (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (κ : ℝ≥0) :
    ∀ᵐ u ∂xiAnnularGraphicalInputLaw Ξ κ, ∀ (n : ℕ) (T : ℝ≥0),
      (xiAnnularEffectiveMarkIds u.1 n T).Finite ∧
      ∀ t ≤ T, restrictInf n (xiAnnularGraphicalPath u t) =
        finpartitionSetoid (xiAnnularGraphicalPrefix u n t) := by
  have hae := xiIndependentAnnularClockLaw_ae_stabilization Ξ
  have hf :
      (xiAnnularGraphicalInputLaw Ξ κ).map Prod.fst = xiIndependentAnnularClockLaw Ξ := by
    unfold xiAnnularGraphicalInputLaw
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  rw [← hf] at hae
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hae] with u hu
  exact fun n T => ⟨(hu n T).1, fun t _ =>
    restrictInf_xiAnnularGraphicalPath u n t (fun m => (hu m t).1)⟩

end Rhone.Coalescent.ExchangeablePartition
