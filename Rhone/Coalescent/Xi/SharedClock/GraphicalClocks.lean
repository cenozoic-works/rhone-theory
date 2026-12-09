/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.KingmanPaintboxClock
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Hom.Lex

/-! # Shared painting and absolute-pair clock input -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
abbrev XiSharedClockIndex := Option (ℕ × ℕ)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
abbrev XiSharedClockInput := (XiSharedClockIndex → ℝ≥0 → ℕ) × (ℕ → ℕ → ℕ)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiSharedClockRate (Ξ : Measure RankedMass) (κ : ℝ≥0) : XiSharedClockIndex → ℝ≥0
  | none => xiPaintboxEventRate Ξ
  | some _ => κ

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiSharedGraphicalClockInputLaw (Ξ : Measure RankedMass) (κ : ℝ≥0) :
    Measure XiSharedClockInput :=
  (Measure.infinitePi (fun i => poissonCommonClockLaw (xiSharedClockRate Ξ κ i))).prod
    (xiGenerationColourStream Ξ (xiPaintboxEventRate Ξ)⁻¹)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedGraphicalClockInputLaw_probability (Ξ : Measure RankedMass) (κ : ℝ≥0)
    (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0) (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) :
    IsProbabilityMeasure (xiSharedGraphicalClockInputLaw Ξ κ) := by
  let _ := xiGenerationColourLaw_isProbabilityMeasure Ξ (xiPaintboxEventRate Ξ)⁻¹
    (xiPaintboxEventRate_inv_mul_intensity Ξ h₀ hfin).le
  unfold xiSharedGraphicalClockInputLaw xiGenerationColourStream
  infer_instance

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedGraphicalClockInputLaw_clockCoordinates (Ξ : Measure RankedMass) (κ : ℝ≥0)
    (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0) (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) :
    let μ := xiSharedGraphicalClockInputLaw Ξ κ
    iIndepFun (fun i (u : XiSharedClockInput) => u.1 i) μ ∧
      ∀ i, μ.map (fun u => u.1 i) = poissonCommonClockLaw (xiSharedClockRate Ξ κ i) := by
  let _ := xiGenerationColourLaw_isProbabilityMeasure Ξ (xiPaintboxEventRate Ξ)⁻¹
    (xiPaintboxEventRate_inv_mul_intensity Ξ h₀ hfin).le
  let ξ : Measure (XiSharedClockIndex → ℝ≥0 → ℕ) :=
    Measure.infinitePi (fun i => poissonCommonClockLaw (xiSharedClockRate Ξ κ i))
  let ρ := xiGenerationColourStream Ξ (xiPaintboxEventRate Ξ)⁻¹
  let _ : IsProbabilityMeasure ρ := by dsimp [ρ, xiGenerationColourStream]; infer_instance
  let _ := xiSharedGraphicalClockInputLaw_probability Ξ κ h₀ hfin
  have hm : (ξ.prod ρ).map Prod.fst = ξ := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hc (i : XiSharedClockIndex) :
      (ξ.prod ρ).map (fun u => u.1 i) = poissonCommonClockLaw (xiSharedClockRate Ξ κ i) := by
    change (ξ.prod ρ).map ((fun w => w i) ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_pi_apply i) measurable_fst, hm]
    exact Measure.infinitePi_map_eval (fun i => poissonCommonClockLaw (xiSharedClockRate Ξ κ i)) i
  have hf (i : XiSharedClockIndex) : Measurable (fun u : XiSharedClockInput => u.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  refine ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map hf).mpr ?_, hc⟩
  change (ξ.prod ρ).map Prod.fst = Measure.infinitePi (fun i => (ξ.prod ρ).map (fun u => u.1 i))
  simp_rw [hc]
  exact hm

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
abbrev XiSharedEvent := XiSharedClockIndex × ℕ

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiSharedEventColour (z : ℕ → ℕ → ℕ) (e : XiSharedEvent) : ℕ → ℕ :=
  match e.1 with
  | none => z e.2
  | some (a, b) => xiBinaryColour a b

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiSharedEventVisible (n : ℕ) : XiSharedEvent → Prop
  | (none, _) => True
  | (some (a, b), _) => a < b ∧ b < n

instance (n : ℕ) : DecidablePred (xiSharedEventVisible n)
  | (none, _) => isTrue trivial
  | (some _, _) => inferInstanceAs (Decidable (_ ∧ _))

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiSharedApplyEventList {n : ℕ} (z : ℕ → ℕ → ℕ) (l : List XiSharedEvent)
    (π : XiPrefixState n) : XiPrefixState n :=
  l.foldl (fun q e => xiLeastCoagulate q (xiSharedEventColour z e)) π

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedApplyEventList_restrictAlong {m n : ℕ} (h : m ≤ n) (z : ℕ → ℕ → ℕ)
    (l : List XiSharedEvent) (π : XiPrefixState n) :
    restrictAlong (Fin.castLE h) (xiSharedApplyEventList z l π) =
      xiSharedApplyEventList z l (restrictAlong (Fin.castLE h) π) := by
  induction l generalizing π with
  | nil => rfl
  | cons e l ih =>
    simp only [xiSharedApplyEventList, List.foldl_cons] at *
    rw [ih, xiLeastCoagulate_restrictAlong]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedApplyEventList_filter {n : ℕ} (z : ℕ → ℕ → ℕ)
    (l : List XiSharedEvent) (π : XiPrefixState n)
    (hord : ∀ a b k, (some (a, b), k) ∈ l → a < b) :
    xiSharedApplyEventList z (l.filter (fun e => decide (xiSharedEventVisible n e))) π =
      xiSharedApplyEventList z l π := by
  induction l generalizing π with
  | nil => rfl
  | cons e l ih =>
    have htail : ∀ a b k, (some (a, b), k) ∈ l → a < b :=
      fun a b k h => hord a b k (List.mem_cons_of_mem _ h)
    rw [List.filter_cons]
    by_cases h : xiSharedEventVisible n e
    · simp only [h, decide_true, ite_true, xiSharedApplyEventList, List.foldl_cons]
      exact ih _ htail
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      rw [ih _ htail]
      cases e with
      | mk i k =>
        cases i with
        | none => exact (h trivial).elim
        | some p =>
          obtain ⟨a, b⟩ := p
          have hlt := hord a b k List.mem_cons_self
          have hb : n ≤ b := Nat.le_of_not_gt (fun hb => h ⟨hlt, hb⟩)
          exact congrArg (xiSharedApplyEventList z l)
            (xiBinaryCoagulate_eq_self_of_outside π a b hb).symm

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiSharedArrival (u : XiSharedClockInput) (e : XiSharedEvent) : ℝ≥0∞ :=
  sInf {s | ∃ t : ℝ≥0, s = (t : ℝ≥0∞) ∧ e.2 < poissonClockRightContinuous (u.1 e.1) t}

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
abbrev xiSharedEventKey (u : XiSharedClockInput) (e : XiSharedEvent) :=
  toLex (xiSharedArrival u e, Encodable.encode e)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiSharedEventLE (u : XiSharedClockInput) (a b : XiSharedEvent) : Prop :=
  xiSharedEventKey u a ≤ xiSharedEventKey u b

instance (u : XiSharedClockInput) : DecidableRel (xiSharedEventLE u) :=
  fun a b => inferInstanceAs (Decidable (xiSharedEventKey u a ≤ xiSharedEventKey u b))

instance (u : XiSharedClockInput) : IsTrans XiSharedEvent (xiSharedEventLE u) :=
  ⟨fun _ _ _ h k => (show xiSharedEventKey u _ ≤ xiSharedEventKey u _ from h).trans k⟩

instance (u : XiSharedClockInput) : Std.Antisymm (xiSharedEventLE u) where
  antisymm a b h k := by
    have he : xiSharedEventKey u a = xiSharedEventKey u b := le_antisymm h k
    exact Encodable.encode_injective (congrArg (fun p => (ofLex p).2) he)

instance (u : XiSharedClockInput) : Std.Total (xiSharedEventLE u) :=
  ⟨fun a b => le_total (xiSharedEventKey u a) (xiSharedEventKey u b)⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiSharedClockPrefix (n : ℕ) : Finset XiSharedClockIndex :=
  insert none ((xiBinaryPairs n).image fun p => some (p.1.val, p.2.val))

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiSharedEventFinset (u : XiSharedClockInput) (n : ℕ) (t : ℝ≥0) : Finset XiSharedEvent :=
  (xiSharedClockPrefix n).biUnion fun i =>
    (range (poissonClockRightContinuous (u.1 i) t)).image fun k => (i, k)

private theorem mem_xiSharedEventFinset (u : XiSharedClockInput) (n : ℕ) (t : ℝ≥0)
    (e : XiSharedEvent) :
    e ∈ xiSharedEventFinset u n t ↔
      xiSharedEventVisible n e ∧ e.2 < poissonClockRightContinuous (u.1 e.1) t := by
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
  simp only [xiSharedEventFinset, mem_biUnion, mem_image, mem_range, ← hvisible]
  constructor
  · rintro ⟨i, hi, k, hk, he⟩
    rw [← he]
    exact ⟨hi, hk⟩
  · rintro ⟨hi, hk⟩
    exact ⟨e.1, hi, e.2, hk, rfl⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiSharedOrderedEvents (u : XiSharedClockInput) (n : ℕ) (t : ℝ≥0) : List XiSharedEvent :=
  (xiSharedEventFinset u n t).sort (xiSharedEventLE u)

private theorem xiSharedOrderedEvents_filter (u : XiSharedClockInput) {m n : ℕ}
    (hm : m ≤ n) (t : ℝ≥0) :
    xiSharedOrderedEvents u m t =
      (xiSharedOrderedEvents u n t).filter (fun e => decide (xiSharedEventVisible m e)) := by
  let s := xiSharedEventFinset u n t
  let l := (s.sort (xiSharedEventLE u)).filter (fun e => decide (xiSharedEventVisible m e))
  have hs : l.toFinset = xiSharedEventFinset u m t := by
    change ((s.sort (xiSharedEventLE u)).filter
      (fun e => decide (xiSharedEventVisible m e))).toFinset = _
    rw [List.toFinset_filter, Finset.sort_toFinset]
    ext e
    simp only [s, mem_filter, decide_eq_true_eq, mem_xiSharedEventFinset]
    have h (h : xiSharedEventVisible m e) : xiSharedEventVisible n e := by
      rcases e with ⟨(_ | ⟨a, b⟩), k⟩
      · exact trivial
      · exact ⟨h.1, h.2.trans_le hm⟩
    tauto
  have hn : l.Nodup := (s.sort_nodup _).filter _
  have hsorted : l.Pairwise (xiSharedEventLE u) := (s.pairwise_sort _).filter _
  change (xiSharedEventFinset u m t).sort (xiSharedEventLE u) = l
  rw [← hs]
  exact (List.toFinset_sort _ hn).mpr hsorted

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiSharedGraphicalPrefix (u : XiSharedClockInput) (n : ℕ) (t : ℝ≥0) : XiPrefixState n :=
  xiSharedApplyEventList u.2 (xiSharedOrderedEvents u n t) ⊥

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedGraphicalPrefix_restrictAlong (u : XiSharedClockInput) {m n : ℕ}
    (h : m ≤ n) (t : ℝ≥0) :
    restrictAlong (Fin.castLE h) (xiSharedGraphicalPrefix u n t) =
      xiSharedGraphicalPrefix u m t := by
  unfold xiSharedGraphicalPrefix
  rw [xiSharedApplyEventList_restrictAlong h, restrictAlong_bot (Fin.castLE_injective h),
    xiSharedOrderedEvents_filter u h t, xiSharedApplyEventList_filter]
  intro a b k hk
  have hmem : (some (a, b), k) ∈ xiSharedEventFinset u n t := by
    apply (Finset.mem_sort (xiSharedEventLE u)).mp
    exact hk
  exact ((mem_xiSharedEventFinset _ _ _ _).mp hmem).1.1

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedArrival_le_iff (u : XiSharedClockInput) (e : XiSharedEvent) (t : ℝ≥0) :
    xiSharedArrival u e ≤ (t : ℝ≥0∞) ↔
      e.2 < poissonClockRightContinuous (u.1 e.1) t := by
  constructor
  · intro ht
    by_contra! hc
    obtain ⟨b, hb, hlocal⟩ := poissonClockRightContinuous_const_right (u.1 e.1) t
    have hle : (b : ℝ≥0∞) ≤ xiSharedArrival u e := by
      apply le_sInf
      rintro _ ⟨s, rfl, he⟩
      exact_mod_cast (show b ≤ s by
        by_contra! hs
        have hle : poissonClockRightContinuous (u.1 e.1) s ≤
            poissonClockRightContinuous (u.1 e.1) t := by
          rcases le_total s t with h | h
          · exact poissonClockRightContinuous_mono _ h
          · exact (hlocal s ⟨h, hs⟩).le
        exact (not_lt_of_ge (hle.trans hc)) he)
    exact (not_lt_of_ge (hle.trans ht)) (by exact_mod_cast hb)
  · intro h
    exact sInf_le ⟨t, rfl, h⟩

private theorem measurable_xiSharedCount (i : XiSharedClockIndex) (t : ℝ≥0) :
    Measurable (fun u : XiSharedClockInput => poissonClockRightContinuous (u.1 i) t) :=
  ((measurable_pi_apply t).comp measurable_poissonClockRightContinuous).comp
    ((measurable_pi_apply i).comp measurable_fst)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem measurable_xiSharedArrival (e : XiSharedEvent) :
    Measurable (fun u => xiSharedArrival u e) := by
  apply measurable_of_Iic
  intro a
  by_cases h : a = ∞
  · simp [h]
  lift a to ℝ≥0 using h
  have he : (fun u => xiSharedArrival u e) ⁻¹' Set.Iic (a : ℝ≥0∞) =
      {u | e.2 < poissonClockRightContinuous (u.1 e.1) a} := by
    ext u
    exact xiSharedArrival_le_iff u e a
  rw [he]
  exact measurableSet_lt measurable_const (measurable_xiSharedCount e.1 a)

private theorem measurableSet_xiSharedEventLE (a b : XiSharedEvent) :
    MeasurableSet {u | xiSharedEventLE u a b} := by
  have he : {u | xiSharedEventLE u a b} =
      {u | xiSharedArrival u a < xiSharedArrival u b} ∪
        {u | xiSharedArrival u a = xiSharedArrival u b ∧
          Encodable.encode a ≤ Encodable.encode b} := by
    ext u
    exact Prod.Lex.toLex_le_toLex
  rw [he]
  refine (measurableSet_lt (measurable_xiSharedArrival a) (measurable_xiSharedArrival b)).union ?_
  by_cases h : Encodable.encode a ≤ Encodable.encode b
  · simpa only [h, and_true] using
      measurableSet_eq_fun (measurable_xiSharedArrival a) (measurable_xiSharedArrival b)
  · simp [h]

private theorem measurableSet_xiSharedEventMember (e : XiSharedEvent) (n : ℕ) (t : ℝ≥0) :
    MeasurableSet {u | e ∈ xiSharedEventFinset u n t} := by
  by_cases h : xiSharedEventVisible n e
  · simpa only [mem_xiSharedEventFinset, h, true_and] using
      measurableSet_lt measurable_const (measurable_xiSharedCount e.1 t)
  · have he : {u | e ∈ xiSharedEventFinset u n t} = ∅ := by
      ext u
      simp [mem_xiSharedEventFinset, h]
    rw [he]
    exact MeasurableSet.empty

private theorem measurableSet_xiSharedEventPairwise (l : List XiSharedEvent) :
    MeasurableSet {u | l.Pairwise (xiSharedEventLE u)} := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have he : {u | (a :: l).Pairwise (xiSharedEventLE u)} =
        (⋂ b : {b // b ∈ l}, {u | xiSharedEventLE u a b}) ∩
          {u | l.Pairwise (xiSharedEventLE u)} := by
      ext u
      simp [List.pairwise_cons, Subtype.forall]
    rw [he]
    exact (MeasurableSet.iInter fun b : {b // b ∈ l} =>
      measurableSet_xiSharedEventLE a b.val).inter ih

private theorem measurable_xiSharedOrderedEvents (n : ℕ) (t : ℝ≥0) :
    @Measurable XiSharedClockInput (List XiSharedEvent) _ ⊤
      (fun u => xiSharedOrderedEvents u n t) := by
  let : MeasurableSpace (List XiSharedEvent) := ⊤
  apply measurable_to_countable'
  intro l
  classical
  by_cases hn : l.Nodup
  · have he : (fun u => xiSharedOrderedEvents u n t) ⁻¹' {l} =
        (⋂ e : XiSharedEvent, if e ∈ l then {u | e ∈ xiSharedEventFinset u n t}
          else {u | e ∈ xiSharedEventFinset u n t}ᶜ) ∩
        {u | l.Pairwise (xiSharedEventLE u)} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter]
      have hf : (∀ e : XiSharedEvent, u ∈ if e ∈ l then {u | e ∈ xiSharedEventFinset u n t}
          else {u | e ∈ xiSharedEventFinset u n t}ᶜ) ↔ l.toFinset = xiSharedEventFinset u n t := by
        rw [Finset.ext_iff]
        simp only [List.mem_toFinset]
        constructor
        · intro h e
          have he := h e
          split_ifs at he with he'
          · exact iff_of_true he' he
          · exact iff_of_false he' he
        · intro h e
          split_ifs with he'
          · exact (h e).mp he'
          · exact fun hm => he' ((h e).mpr hm)
      rw [hf]
      constructor
      · intro h
        rw [← h, xiSharedOrderedEvents]
        exact ⟨sort_toFinset _ _, pairwise_sort _ _⟩
      · rintro ⟨hl, hpair⟩
        rw [xiSharedOrderedEvents, ← hl]
        exact (List.toFinset_sort _ hn).mpr hpair
    rw [he]
    refine (MeasurableSet.iInter fun e => ?_).inter (measurableSet_xiSharedEventPairwise l)
    split_ifs
    · exact measurableSet_xiSharedEventMember e n t
    · exact (measurableSet_xiSharedEventMember e n t).compl
  · have he : (fun u => xiSharedOrderedEvents u n t) ⁻¹' {l} = (∅ : Set XiSharedClockInput) := by
      ext u
      constructor
      · intro h
        have h' : xiSharedOrderedEvents u n t = l := h
        exact hn (h' ▸ sort_nodup _ _)
      · exact False.elim
    rw [he]
    exact MeasurableSet.empty

private theorem measurable_xiSharedApplyEventList {n : ℕ} (events : List XiSharedEvent)
    {p : (ℕ → ℕ → ℕ) → XiPrefixState n} (hp : Measurable p) :
    Measurable (fun z => xiSharedApplyEventList z events (p z)) := by
  induction events generalizing p with
  | nil => exact hp
  | cons e l ih =>
    have he : Measurable (fun z : ℕ → ℕ → ℕ => xiSharedEventColour z e) := by
      rcases e with ⟨(_ | ⟨a, b⟩), k⟩
      · exact measurable_pi_apply k
      · exact measurable_const
    have hc : Measurable (fun x : XiPrefixState n × (ℕ → ℕ) => xiLeastCoagulate x.1 x.2) :=
      measurable_from_prod_countable_right measurable_xiLeastCoagulate
    let q (z : ℕ → ℕ → ℕ) : XiPrefixState n := xiLeastCoagulate (p z) (xiSharedEventColour z e)
    have hq : Measurable q := hc.comp (f := fun z => (p z, xiSharedEventColour z e))
      (hp.prodMk he)
    exact ih (p := q) hq

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem measurable_xiSharedGraphicalPrefix (n : ℕ) (t : ℝ≥0) :
    Measurable (fun u => xiSharedGraphicalPrefix u n t) := by
  let : MeasurableSpace (List XiSharedEvent) := ⊤
  let f (x : List XiSharedEvent × (ℕ → ℕ → ℕ)) := xiSharedApplyEventList (n := n) x.2 x.1 ⊥
  have hf : Measurable f := measurable_from_prod_countable_right fun l =>
    measurable_xiSharedApplyEventList l measurable_const
  let g (u : XiSharedClockInput) : List XiSharedEvent × (ℕ → ℕ → ℕ) :=
    (xiSharedOrderedEvents u n t, u.2)
  have hg : Measurable g := (measurable_xiSharedOrderedEvents n t).prodMk measurable_snd
  exact hf.comp (f := g) hg

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
@[instance_reducible]
def xiSharedGraphicalPath (u : XiSharedClockInput) (t : ℝ≥0) : EInf :=
  infinitePartitionOfObservations (fun n => xiSharedGraphicalPrefix u n t)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem measurable_xiSharedGraphicalPath : Measurable xiSharedGraphicalPath := by
  exact Measurable.of_eval fun t => measurable_infinitePartitionOfObservations.comp
    (Measurable.of_eval fun n => measurable_xiSharedGraphicalPrefix n t)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem restrictInf_xiSharedGraphicalPath (u : XiSharedClockInput) (n : ℕ) (t : ℝ≥0) :
    restrictInf n (xiSharedGraphicalPath u t) =
      finpartitionSetoid (xiSharedGraphicalPrefix u n t) := by
  apply infinitePartitionOfObservations_restrict
  intro m
  rw [restrictLast_eq_restrictAlong]
  exact xiSharedGraphicalPrefix_restrictAlong u (Nat.le_succ m) t

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedEventFinset_mono_time (u : XiSharedClockInput) (n : ℕ) :
    Monotone (xiSharedEventFinset u n) := by
  intro s t hst e he
  rw [mem_xiSharedEventFinset] at he ⊢
  exact ⟨he.1, he.2.trans_le (poissonClockRightContinuous_mono _ hst)⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedOrderedEvents_append_time (u : XiSharedClockInput) (n : ℕ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    xiSharedOrderedEvents u n t = xiSharedOrderedEvents u n s ++
      (xiSharedEventFinset u n t \ xiSharedEventFinset u n s).sort (xiSharedEventLE u) := by
  let S := xiSharedEventFinset u n s
  let T := xiSharedEventFinset u n t
  let r := xiSharedEventLE u
  let L := S.sort r ++ (T \ S).sort r
  have hst' : S ⊆ T := xiSharedEventFinset_mono_time u n hst
  have he : L.toFinset = T := by
    change (S.sort r ++ (T \ S).sort r).toFinset = T
    rw [List.toFinset_append, sort_toFinset, sort_toFinset]
    exact union_sdiff_of_subset hst'
  have hnd : L.Nodup := by
    unfold L
    rw [List.nodup_append']
    refine ⟨sort_nodup _ _, sort_nodup _ _, ?_⟩
    intro e he hs
    exact (mem_sdiff.mp ((mem_sort r).mp hs)).2 ((mem_sort r).mp he)
  have hp : L.Pairwise r := by
    unfold L
    rw [List.pairwise_append]
    refine ⟨pairwise_sort _ _, pairwise_sort _ _, ?_⟩
    intro a ha b hb
    have had : a ∈ S := (mem_sort r).mp ha
    have hbd : b ∈ T \ S := (mem_sort r).mp hb
    have had' := (mem_xiSharedEventFinset u n s a).mp had
    have hbd' := (mem_xiSharedEventFinset u n t b).mp (mem_sdiff.mp hbd).1
    have hstop : ¬ b.2 < poissonClockRightContinuous (u.1 b.1) s :=
      fun hk => (mem_sdiff.mp hbd).2 ((mem_xiSharedEventFinset u n s b).mpr ⟨hbd'.1, hk⟩)
    have has : xiSharedArrival u a ≤ (s : ℝ≥0∞) := (xiSharedArrival_le_iff u a s).mpr had'.2
    have hbs : (s : ℝ≥0∞) < xiSharedArrival u b :=
      lt_of_not_ge (fun h => hstop ((xiSharedArrival_le_iff u b s).mp h))
    exact Prod.Lex.toLex_le_toLex.mpr (Or.inl (has.trans_lt hbs))
  change T.sort r = L
  rw [← he]
  exact (List.toFinset_sort r hnd).mpr hp

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedGraphicalPrefix_advance_time (u : XiSharedClockInput) (n : ℕ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    xiSharedGraphicalPrefix u n t = xiSharedApplyEventList u.2
      ((xiSharedEventFinset u n t \ xiSharedEventFinset u n s).sort (xiSharedEventLE u))
      (xiSharedGraphicalPrefix u n s) := by
  simp only [xiSharedGraphicalPrefix, xiSharedOrderedEvents_append_time u n hst,
    xiSharedApplyEventList, List.foldl_append]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedEventFinset_card (u : XiSharedClockInput) (n : ℕ) (t : ℝ≥0) :
    (xiSharedEventFinset u n t).card =
      ∑ i ∈ xiSharedClockPrefix n, poissonClockRightContinuous (u.1 i) t := by
  rw [xiSharedEventFinset, card_biUnion]
  · apply sum_congr rfl
    intro i _
    rw [card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), card_range]
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro e hi hj
    obtain ⟨a, _, ha⟩ := mem_image.mp hi
    obtain ⟨b, _, hb⟩ := mem_image.mp hj
    exact hij (congrArg Prod.fst (ha.trans hb.symm))

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedEventFinset_card_sdiff (u : XiSharedClockInput) (n : ℕ) {s t : ℝ≥0}
    (hst : s ≤ t) :
    (xiSharedEventFinset u n t \ xiSharedEventFinset u n s).card =
      ∑ i ∈ xiSharedClockPrefix n,
        (poissonClockRightContinuous (u.1 i) t - poissonClockRightContinuous (u.1 i) s) := by
  rw [card_sdiff_of_subset (xiSharedEventFinset_mono_time u n hst),
    xiSharedEventFinset_card, xiSharedEventFinset_card, sum_tsub_distrib]
  exact fun i _ => poissonClockRightContinuous_mono _ hst

end Rhone.Coalescent.ExchangeablePartition
