/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Annular.Coherence

/-! # Measurability of finite and full annular graphical paths -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory Set
open scoped NNReal ENNReal

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

private theorem measurable_binaryInput :
    Measurable xiAnnularBinaryInput := by
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro i
    cases i
    · exact measurable_const
    · exact (measurable_pi_apply _).comp measurable_snd
  · exact measurable_const

private theorem measurable_annularClock (m : ℕ) :
    Measurable (fun u : XiAnnularGraphicalInput => (u.1 m).1) :=
  measurable_fst.comp ((measurable_pi_apply m).comp measurable_fst)

private theorem measurable_annularColour (m k : ℕ) :
    Measurable (fun u : XiAnnularGraphicalInput => (u.1 m).2 k) :=
  (measurable_pi_apply k).comp (measurable_snd.comp
    ((measurable_pi_apply m).comp measurable_fst))

private theorem measurable_annularArrival (e : XiAnnularGraphicalEvent) :
    Measurable (fun u => xiAnnularGraphicalArrival u e) := by
  rcases e with ⟨m, k⟩ | e
  · have h : Measurable (fun u : XiAnnularGraphicalInput =>
        ((fun _ : XiSharedClockIndex => (u.1 m).1), (u.1 m).2)) :=
      (Measurable.of_eval fun _ => measurable_annularClock m).prodMk
        (measurable_snd.comp ((measurable_pi_apply m).comp measurable_fst))
    exact (measurable_xiSharedArrival (none, k)).comp h
  · exact (measurable_xiSharedArrival e).comp measurable_binaryInput

private theorem measurable_annularGraphicalColour (e : XiAnnularGraphicalEvent) :
    Measurable (fun u => xiAnnularGraphicalColour u e) := by
  rcases e with ⟨m, k⟩ | e
  · exact measurable_annularColour m k
  · change Measurable (fun _ : XiAnnularGraphicalInput => xiSharedEventColour (fun _ _ => 0) e)
    exact measurable_const

private theorem measurableSet_annularEventLE (a b : XiAnnularGraphicalEvent) :
    MeasurableSet {u | xiAnnularGraphicalEventLE u a b} := by
  have he : {u | xiAnnularGraphicalEventLE u a b} =
      {u | xiAnnularGraphicalArrival u a < xiAnnularGraphicalArrival u b} ∪
        {u | xiAnnularGraphicalArrival u a = xiAnnularGraphicalArrival u b ∧
          Encodable.encode a ≤ Encodable.encode b} := by
    ext u
    exact Prod.Lex.toLex_le_toLex
  rw [he]
  refine (measurableSet_lt (measurable_annularArrival a) (measurable_annularArrival b)).union ?_
  by_cases h : Encodable.encode a ≤ Encodable.encode b
  · simpa only [h, and_true] using
      measurableSet_eq_fun (measurable_annularArrival a) (measurable_annularArrival b)
  · simp [h]

private theorem measurableSet_annularMember (n M : ℕ) (t : ℝ≥0) (e : XiAnnularGraphicalEvent) :
    MeasurableSet {u | e ∈ xiAnnularGraphicalEvents u n t
      (xiTruncatedAnnularEffectiveMarkFinset u.1 n M t)} := by
  rcases e with ⟨m, k⟩ | e
  · simp only [mem_truncatedAnnularGraphicalEvents, xiAnnularEventVisible]
    by_cases hm : m < M
    · simp only [hm, true_and]
      exact (measurable_annularColour m k (measurableSet_xiEffectivePaintMark n)).inter
        (measurableSet_lt measurable_const
          (((measurable_pi_apply t).comp measurable_poissonClockRightContinuous).comp
            (measurable_annularClock m)))
    · simp [hm]
  · simp only [mem_truncatedAnnularGraphicalEvents, xiAnnularEventVisible]
    by_cases he : e.1.isSome ∧ xiSharedEventVisible n e
    · simp only [he, true_and]
      exact measurableSet_lt measurable_const
        (((measurable_pi_apply t).comp measurable_poissonClockRightContinuous).comp
          (((measurable_pi_apply e.1).comp measurable_fst).comp measurable_binaryInput))
    · simp [he]

private theorem measurableSet_annularPairwise (l : List XiAnnularGraphicalEvent) :
    MeasurableSet {u | l.Pairwise (xiAnnularGraphicalEventLE u)} := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have he : {u | (a :: l).Pairwise (xiAnnularGraphicalEventLE u)} =
        (⋂ b : {b // b ∈ l}, {u | xiAnnularGraphicalEventLE u a b}) ∩
          {u | l.Pairwise (xiAnnularGraphicalEventLE u)} := by
      ext u
      simp [List.pairwise_cons, Subtype.forall]
    rw [he]
    exact (MeasurableSet.iInter fun b : {b // b ∈ l} =>
      measurableSet_annularEventLE a b.val).inter ih

private theorem measurable_truncatedAnnularOrder (n M : ℕ) (t : ℝ≥0) :
    @Measurable XiAnnularGraphicalInput (List XiAnnularGraphicalEvent) _ ⊤
      (fun u => (xiAnnularGraphicalEvents u n t
        (xiTruncatedAnnularEffectiveMarkFinset u.1 n M t)).sort (xiAnnularGraphicalEventLE u)) := by
  let : MeasurableSpace (List XiAnnularGraphicalEvent) := ⊤
  let S (u : XiAnnularGraphicalInput) :=
    xiAnnularGraphicalEvents u n t (xiTruncatedAnnularEffectiveMarkFinset u.1 n M t)
  let L (u : XiAnnularGraphicalInput) := (S u).sort (xiAnnularGraphicalEventLE u)
  change Measurable L
  apply measurable_to_countable'
  intro l
  classical
  by_cases hn : l.Nodup
  · let B (e : XiAnnularGraphicalEvent) : Set XiAnnularGraphicalInput :=
      if e ∈ l then {u | e ∈ S u} else {u | e ∈ S u}ᶜ
    have hm (e : XiAnnularGraphicalEvent) : MeasurableSet (B e) := by
      simp only [B]
      split_ifs
      · exact measurableSet_annularMember n M t e
      · exact (measurableSet_annularMember n M t e).compl
    have he : L ⁻¹' {l} = (⋂ e, B e) ∩ {u | l.Pairwise (xiAnnularGraphicalEventLE u)} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq]
      have hB : (∀ e, u ∈ B e) ↔ l.toFinset = S u := by
        rw [Finset.ext_iff]
        simp only [List.mem_toFinset]
        constructor
        · intro h e
          have he := h e
          simp only [B] at he
          split_ifs at he with he'
          · exact iff_of_true he' he
          · exact iff_of_false he' he
        · intro h e
          simp only [B]
          split_ifs with he'
          · exact (h e).mp he'
          · exact fun hm => he' ((h e).mpr hm)
      rw [hB]
      constructor
      · intro h
        rw [← h]
        exact ⟨sort_toFinset _ _, pairwise_sort _ _⟩
      · rintro ⟨hl, hpair⟩
        change (S u).sort (xiAnnularGraphicalEventLE u) = l
        rw [← hl]
        exact (List.toFinset_sort _ hn).mpr hpair
    rw [he]
    exact (MeasurableSet.iInter hm).inter (measurableSet_annularPairwise l)
  · have he : L ⁻¹' {l} = ∅ := by
      ext u
      constructor
      · intro hu
        have h : L u = l := hu
        exact hn (h ▸ sort_nodup _ _)
      · exact False.elim
    rw [he]
    exact MeasurableSet.empty

private theorem measurable_annularFold {n : ℕ} (l : List XiAnnularGraphicalEvent)
    {p : XiAnnularGraphicalInput → XiPrefixState n} (hp : Measurable p) :
    Measurable (fun u => l.foldl
      (fun q e => xiLeastCoagulate q (xiAnnularGraphicalColour u e)) (p u)) := by
  induction l generalizing p with
  | nil => exact hp
  | cons e l ih =>
    have hc : Measurable (fun x : XiPrefixState n × (ℕ → ℕ) => xiLeastCoagulate x.1 x.2) :=
      measurable_from_prod_countable_right measurable_xiLeastCoagulate
    let p' (u : XiAnnularGraphicalInput) := xiLeastCoagulate (p u) (xiAnnularGraphicalColour u e)
    have hp' : Measurable p' := hc.comp (f := fun u => (p u, xiAnnularGraphicalColour u e))
      (hp.prodMk (measurable_annularGraphicalColour e))
    exact ih (p := p') hp'

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem measurable_xiTruncatedAnnularGraphicalPrefix (n M : ℕ) (t : ℝ≥0) :
    Measurable (fun u => xiTruncatedAnnularGraphicalPrefix u n M t) := by
  let : MeasurableSpace (List XiAnnularGraphicalEvent) := ⊤
  let f (x : List XiAnnularGraphicalEvent × XiAnnularGraphicalInput) := x.1.foldl
    (fun (q : XiPrefixState n) e => xiLeastCoagulate q (xiAnnularGraphicalColour x.2 e)) ⊥
  have hf : Measurable f :=
    measurable_from_prod_countable_right fun l => by
      change Measurable (fun u => l.foldl
        (fun (q : XiPrefixState n) e => xiLeastCoagulate q (xiAnnularGraphicalColour u e)) ⊥)
      exact measurable_annularFold l (p := fun _ => ⊥) measurable_const
  let g (u : XiAnnularGraphicalInput) : List XiAnnularGraphicalEvent × XiAnnularGraphicalInput :=
    ((xiAnnularGraphicalEvents u n t (xiTruncatedAnnularEffectiveMarkFinset u.1 n M t)).sort
      (xiAnnularGraphicalEventLE u), u)
  have hg : Measurable g := (measurable_truncatedAnnularOrder n M t).prodMk measurable_id
  exact hf.comp (f := g) hg

private theorem measurableSet_annularEffectiveIds (n : ℕ) (t : ℝ≥0) (e : ℕ × ℕ) :
    MeasurableSet {u : XiAnnularGraphicalInput | e ∈ xiAnnularEffectiveMarkIds u.1 n t} := by
  exact (measurableSet_lt measurable_const
    (((measurable_pi_apply t).comp measurable_poissonClockRightContinuous).comp
      (measurable_annularClock e.1))).inter
    (measurable_annularColour e.1 e.2 (measurableSet_xiEffectivePaintMark n))

private theorem measurableSet_annularEffectiveIds_finite (n : ℕ) (t : ℝ≥0) :
    MeasurableSet {u : XiAnnularGraphicalInput | (xiAnnularEffectiveMarkIds u.1 n t).Finite} := by
  let B (m : ℕ) := ⋂ e : ℕ × ℕ, if e.1 < m then univ
    else {u : XiAnnularGraphicalInput | e ∈ xiAnnularEffectiveMarkIds u.1 n t}ᶜ
  have he : {u : XiAnnularGraphicalInput | (xiAnnularEffectiveMarkIds u.1 n t).Finite} =
      ⋃ m : ℕ, B m := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, B, Set.mem_iInter]
    constructor
    · intro h
      obtain ⟨M, hM⟩ := xiAnnularEffectiveMarkIds_eventually_truncation h
      refine ⟨M, fun e => ?_⟩
      by_cases he : e.1 < M
      · simp [he]
      · rw [ite_eq_right he]
        intro hb
        exact he ((inter_eq_left.mp (hM M le_rfl t le_rfl)) hb)
    · rintro ⟨M, hM⟩
      apply (xiTruncatedAnnularEffectiveMarkFinset u.1 n M t).finite_toSet.subset
      intro e he
      apply (mem_xiTruncatedAnnularEffectiveMarkFinset u.1 n M t e).mpr
      refine ⟨he, ?_⟩
      change e.1 < M
      by_contra h
      have h' := hM e
      rw [ite_eq_right h] at h'
      exact h' he
  rw [he]
  refine MeasurableSet.iUnion fun m => MeasurableSet.iInter fun e => ?_
  split_ifs
  · exact MeasurableSet.univ
  · exact (measurableSet_annularEffectiveIds n t e).compl

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem measurable_xiAnnularGraphicalPrefix (n : ℕ) (t : ℝ≥0) :
    Measurable (fun u => xiAnnularGraphicalPrefix u n t) := by
  classical
  let G : Set XiAnnularGraphicalInput := {u | (xiAnnularEffectiveMarkIds u.1 n t).Finite}
  have hG : MeasurableSet G := measurableSet_annularEffectiveIds_finite n t
  let f (m : ℕ) (u : XiAnnularGraphicalInput) := xiTruncatedAnnularGraphicalPrefix u n m t
  have hf (m : ℕ) : Measurable (f m) := measurable_xiTruncatedAnnularGraphicalPrefix n m t
  apply measurable_to_countable'
  intro q
  let B := ⋃ M : ℕ, ⋂ m : ℕ, if M ≤ m then f m ⁻¹' {q} else univ
  have hB : MeasurableSet B := by
    refine MeasurableSet.iUnion fun M => MeasurableSet.iInter fun m => ?_
    split_ifs
    · exact hf m (measurableSet_singleton _)
    · exact MeasurableSet.univ
  have he : (fun u => xiAnnularGraphicalPrefix u n t) ⁻¹' {q} =
      (G ∩ B) ∪ (if q = ⊥ then Gᶜ else ∅) := by
    ext u
    by_cases hu : (xiAnnularEffectiveMarkIds u.1 n t).Finite
    · obtain ⟨M, hM⟩ := xiTruncatedAnnularGraphicalPrefix_eventually_eq u n hu
      have hm (m : ℕ) (h : M ≤ m) : f m u = xiAnnularGraphicalPrefix u n t := hM m h t le_rfl
      simp only [G, Set.mem_ofPred_eq, hu, Set.mem_inter_iff, true_and, Set.mem_union,
        Set.mem_preimage, Set.mem_singleton_iff]
      have hz : u ∉ (if q = ⊥ then Gᶜ else ∅) := by split_ifs <;> simp [G, hu]
      rw [or_iff_left hz]
      simp only [B, Set.mem_iUnion, Set.mem_iInter]
      constructor
      · intro h
        refine ⟨M, fun m => ?_⟩
        by_cases hle : M ≤ m
        · simp [hle, hm m hle, h]
        · simp [hle]
      · rintro ⟨N, hN⟩
        have h := hN (max M N)
        rw [ite_eq_left (le_max_right M N)] at h
        exact (hm _ (le_max_left M N)).symm.trans h
    · simp only [G, Set.mem_ofPred_eq, hu, Set.mem_inter_iff, false_and, Set.mem_union,
        false_or, Set.mem_preimage, Set.mem_singleton_iff]
      split_ifs with h <;> simp [xiAnnularGraphicalPrefix, hu, h, eq_comm]
  rw [he]
  refine (hG.inter hB).union ?_
  split_ifs
  · exact hG.compl
  · exact MeasurableSet.empty

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem measurable_xiAnnularGraphicalPath : Measurable xiAnnularGraphicalPath := by
  exact Measurable.of_eval fun t => measurable_infinitePartitionOfObservations.comp
    (Measurable.of_eval fun n => measurable_xiAnnularGraphicalPrefix n t)

end Rhone.Coalescent.ExchangeablePartition
