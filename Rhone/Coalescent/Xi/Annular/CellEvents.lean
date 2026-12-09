/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Annular.MeshIndex
public import Rhone.Coalescent.Xi.Annular.Coherence

/-! # Actual annular events in a single mesh cell -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset
open scoped ENNReal NNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiAnnularMeshEvent {M n : ℕ} (i : XiAnnularMeshSource M n) (k : ℕ) :
    XiAnnularGraphicalEvent :=
  match i with
  | .inl m => .inl (m.val, k)
  | .inr p => .inr (some (xiAnnularBinaryPairIndex p), k)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalArrival_le_iff (u : XiAnnularGraphicalInput) {M n : ℕ}
    (i : XiAnnularMeshSource M n) (k : ℕ) (t : ℝ≥0) :
    xiAnnularGraphicalArrival u (xiAnnularMeshEvent i k) ≤ (t : ℝ≥0∞) ↔
      k < poissonClockRightContinuous (xiAnnularMeshSourceInput u i).1 t := by
  cases i with
  | inl m =>
    exact xiSharedArrival_le_iff (fun _ => (u.1 m.val).1, (u.1 m.val).2) (none, k) t
  | inr p =>
    exact xiSharedArrival_le_iff (xiAnnularBinaryInput u) (some (xiAnnularBinaryPairIndex p), k) t

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalColour_meshEvent (u : XiAnnularGraphicalInput) {M n : ℕ}
    (i : XiAnnularMeshSource M n) (k : ℕ) :
    xiAnnularGraphicalColour u (xiAnnularMeshEvent i k) = (xiAnnularMeshSourceInput u i).2 k := by
  cases i <;> rfl

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiAnnularCutoffEvents (u : XiAnnularGraphicalInput) (M n : ℕ) (t : ℝ≥0) :
    Finset XiAnnularGraphicalEvent :=
  xiAnnularGraphicalEvents u n t (xiTruncatedAnnularEffectiveMarkFinset u.1 n M t)

private theorem mem_xiAnnularCutoffEvents_iff (u : XiAnnularGraphicalInput) (M n : ℕ) (t : ℝ≥0)
    (e : XiAnnularGraphicalEvent) :
    e ∈ xiAnnularCutoffEvents u M n t ↔ xiAnnularEventVisible u n e ∧
      ∃ (i : XiAnnularMeshSource M n) (j : ℕ), e = xiAnnularMeshEvent i j ∧
        j < poissonClockRightContinuous (xiAnnularMeshSourceInput u i).1 t := by
  rw [xiAnnularCutoffEvents, mem_truncatedAnnularGraphicalEvents]
  apply and_congr_right
  intro he
  rcases e with ⟨m, k⟩ | ⟨(_ | ⟨a, b⟩), j⟩
  · constructor
    · rintro ⟨hm, hk⟩
      exact ⟨.inl ⟨m, hm⟩, k, rfl, hk⟩
    · rintro ⟨(i | a), j, hEq, hj⟩
      · injection hEq with hEq
        obtain ⟨hm, rfl⟩ := Prod.mk.inj hEq
        rw [hm]
        exact ⟨i.isLt, hj⟩
      · simp [xiAnnularMeshEvent] at hEq
  · simp [xiAnnularEventVisible] at he
  · constructor
    · intro h
      have ha : a < b := he.2.1
      have hb : b < n := he.2.2
      let x : xiBinaryPairs n := ⟨(⟨a, ha.trans hb⟩, ⟨b, hb⟩), by
        simp only [xiBinaryPairs, mem_filter, mem_univ, true_and]
        exact ha⟩
      exact ⟨.inr x, j, rfl, h⟩
    · rintro ⟨(i | i), k, hEq, hk⟩
      · simp [xiAnnularMeshEvent] at hEq
      · injection hEq with hEq
        obtain ⟨hpair, rfl⟩ := Prod.mk.inj hEq
        change j < poissonClockRightContinuous ((xiAnnularBinaryInput u).1 (some (a, b))) t
        rw [hpair]
        exact hk

private theorem xiAnnularCutoffEvents_meshEvent_injective {M n : ℕ} :
    Function.Injective (fun ij : XiAnnularMeshSource M n × ℕ =>
      xiAnnularMeshEvent ij.1 ij.2) := by
  rintro ⟨(a | a), j⟩ ⟨(b | b), k⟩ h
  · simp only [xiAnnularMeshEvent, Sum.inl.injEq, Prod.mk.injEq] at h
    obtain ⟨hval, rfl⟩ := h
    rw [Fin.ext hval]
  · simp [xiAnnularMeshEvent] at h
  · simp [xiAnnularMeshEvent] at h
  · simp only [xiAnnularMeshEvent, Sum.inr.injEq, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨hval, rfl⟩ := h
    have hab : a = b := Subtype.ext
      (Prod.ext (Fin.ext (congrArg Prod.fst hval)) (Fin.ext (congrArg Prod.snd hval)))
    rw [hab]

private theorem mem_xiAnnularCutoffEvents_next (u : XiAnnularGraphicalInput) (M n : ℕ) {s t : ℝ≥0}
    (e : XiAnnularGraphicalEvent) :
    e ∈ xiAnnularCutoffEvents u M n t \ xiAnnularCutoffEvents u M n s ↔
      xiAnnularEventVisible u n e ∧
      ∃ (i : XiAnnularMeshSource M n) (j : ℕ), e = xiAnnularMeshEvent i j ∧
        poissonClockRightContinuous (xiAnnularMeshSourceInput u i).1 s ≤ j ∧
        j < poissonClockRightContinuous (xiAnnularMeshSourceInput u i).1 t := by
  classical
  rw [Finset.mem_sdiff, mem_xiAnnularCutoffEvents_iff, mem_xiAnnularCutoffEvents_iff]
  constructor
  · rintro ⟨⟨he, i, j, hr, hj⟩, hnot⟩
    exact ⟨he, i, j, hr, Nat.le_of_not_gt (fun h => hnot ⟨he, i, j, hr, h⟩), hj⟩
  · rintro ⟨he, i, j, hr, hs, ht⟩
    refine ⟨⟨he, i, j, hr, ht⟩, ?_⟩
    rintro ⟨_, i', j', hr', hs'⟩
    have hh : (i, j) = (i', j') :=
      xiAnnularCutoffEvents_meshEvent_injective (hr.symm.trans hr')
    rw [Prod.mk.inj hh |>.1, Prod.mk.inj hh |>.2] at hs
    exact (not_lt_of_ge hs) hs'

private theorem cutoffOrder_append (u : XiAnnularGraphicalInput) (M n : ℕ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (xiAnnularCutoffEvents u M n t).sort (xiAnnularGraphicalEventLE u) =
      (xiAnnularCutoffEvents u M n s).sort (xiAnnularGraphicalEventLE u) ++
      ((xiAnnularCutoffEvents u M n t) \ (xiAnnularCutoffEvents u M n s)).sort
        (xiAnnularGraphicalEventLE u) := by
  classical
  let S := xiAnnularCutoffEvents u M n s
  let T := xiAnnularCutoffEvents u M n t
  let r := xiAnnularGraphicalEventLE u
  let L := S.sort r ++ (T \ S).sort r
  have hsub : S ⊆ T := by
    intro e he
    obtain ⟨he, i, j, hr, hj⟩ := (mem_xiAnnularCutoffEvents_iff u M n s e).mp he
    exact (mem_xiAnnularCutoffEvents_iff u M n t e).mpr
      ⟨he, i, j, hr, hj.trans_le (poissonClockRightContinuous_mono _ hst)⟩
  have hL : L.toFinset = T := by
    unfold L
    rw [List.toFinset_append, sort_toFinset, sort_toFinset, union_sdiff_of_subset hsub]
  have hn : L.Nodup := by
    unfold L
    rw [List.nodup_append']
    refine ⟨sort_nodup _ _, sort_nodup _ _, fun a ha hb => ?_⟩
    exact (mem_sdiff.mp ((mem_sort r).mp hb)).2 ((mem_sort r).mp ha)
  have hp : L.Pairwise r := by
    unfold L
    rw [List.pairwise_append]
    refine ⟨pairwise_sort _ _, pairwise_sort _ _, fun a ha b hb => ?_⟩
    have ha' := (mem_sort r).mp ha
    have hb' := (mem_sort r).mp hb
    obtain ⟨_, i, j, rfl, h⟩ := (mem_xiAnnularCutoffEvents_iff u M n s a).mp ha'
    obtain ⟨_, i', j', rfl, hs, _⟩ := (mem_xiAnnularCutoffEvents_next u M n b).mp hb'
    have has := (xiAnnularGraphicalArrival_le_iff u i j s).mpr h
    have hbs := lt_of_not_ge fun hb => (not_lt_of_ge hs)
      ((xiAnnularGraphicalArrival_le_iff u i' j' s).mp hb)
    exact Prod.Lex.toLex_le_toLex.mpr (Or.inl (has.trans_lt hbs))
  change T.sort r = L
  rw [← hL]
  exact (List.toFinset_sort _ hn).mpr hp

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiTruncatedAnnularGraphicalPrefix_advance (u : XiAnnularGraphicalInput) (M n : ℕ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    xiTruncatedAnnularGraphicalPrefix u n M t =
      ((xiAnnularCutoffEvents u M n t \ xiAnnularCutoffEvents u M n s).sort
          (xiAnnularGraphicalEventLE u)).foldl
        (fun q e => xiLeastCoagulate q (xiAnnularGraphicalColour u e))
        (xiTruncatedAnnularGraphicalPrefix u n M s) := by
  unfold xiTruncatedAnnularGraphicalPrefix xiAnnularGraphicalReadPrefix
  change ((xiAnnularCutoffEvents u M n t).sort _).foldl _ _ = _
  rw [cutoffOrder_append u M n hst, List.foldl_append]
  rfl

private def countThrough (u : XiAnnularGraphicalInput) {M n : ℕ}
    (i : XiAnnularMeshSource M n) (t : ℝ≥0) :=
  poissonClockRightContinuous (xiAnnularMeshSourceInput u i).1 t

private theorem countThrough_le (u : XiAnnularGraphicalInput) {M n : ℕ}
    (i : XiAnnularMeshSource M n) {s t : ℝ≥0} (hst : s ≤ t) :
    countThrough u i s ≤ countThrough u i t :=
  poissonClockRightContinuous_mono _ hst

private theorem effective_update_eq_self_of_not_visible (u : XiAnnularGraphicalInput) {M n : ℕ}
    (π : XiPrefixState n) (i : XiAnnularMeshSource M n) (j : ℕ)
    (h : ¬xiAnnularEventVisible u n (xiAnnularMeshEvent i j)) :
    xiLeastCoagulate π (xiAnnularGraphicalColour u (xiAnnularMeshEvent i j)) = π := by
  cases i with
  | inl m => exact xiLeastCoagulate_eq_self_of_notMem_effectivePaintMark π h
  | inr p =>
    have hp : p.val.1 < p.val.2 := (Finset.mem_filter.mp p.property).2
    exact (h ⟨rfl, Fin.lt_def.mp hp, p.val.2.isLt⟩).elim

private theorem cutoffPrefix_eq_of_zero_increment (u : XiAnnularGraphicalInput) (M n : ℕ)
    {s t : ℝ≥0} (h : s ≤ t)
    (hz : ∀ i : XiAnnularMeshSource M n, countThrough u i t - countThrough u i s = 0) :
    xiTruncatedAnnularGraphicalPrefix u n M t = xiTruncatedAnnularGraphicalPrefix u n M s := by
  have he : xiAnnularCutoffEvents u M n t \ xiAnnularCutoffEvents u M n s = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨_, i, j, _, hs, ht⟩ := (mem_xiAnnularCutoffEvents_next u M n a).mp ha
    change countThrough u i s ≤ j at hs
    change j < countThrough u i t at ht
    have hm := hz i
    omega
  rw [xiTruncatedAnnularGraphicalPrefix_advance u M n h, he, sort_empty, List.foldl_nil]

private theorem cutoffPrefix_eq_of_one_increment {M n : ℕ}
    (u : XiAnnularGraphicalInput) (i : XiAnnularMeshSource M n) {s t : ℝ≥0} (h : s ≤ t)
    (hδ : ∀ a : XiAnnularMeshSource M n, countThrough u a t - countThrough u a s =
      if a = i then 1 else 0) :
    xiTruncatedAnnularGraphicalPrefix u n M t =
      xiLeastCoagulate (xiTruncatedAnnularGraphicalPrefix u n M s)
        ((xiAnnularMeshSourceInput u i).2 (countThrough u i s)) := by
  classical
  let r := countThrough u i s
  let e := xiAnnularMeshEvent i r
  have hr : countThrough u i t = r + 1 := by
    have hi := hδ i
    simp at hi
    dsimp only [r]
    omega
  have hmem (a : XiAnnularGraphicalEvent) :
      a ∈ xiAnnularCutoffEvents u M n t \ xiAnnularCutoffEvents u M n s ↔
        a = e ∧ xiAnnularEventVisible u n e := by
    rw [mem_xiAnnularCutoffEvents_next]
    constructor
    · rintro ⟨ha, j, k, he, hl, hr'⟩
      change countThrough u j s ≤ k at hl
      change k < countThrough u j t at hr'
      have hji : j = i := by
        by_contra hh
        have hδj := hδ j
        rw [ite_eq_right hh] at hδj
        omega
      subst j
      rw [hr] at hr'
      have hk : k = r := by change r ≤ k at hl; omega
      subst k
      refine ⟨he, ?_⟩
      change xiAnnularEventVisible u n (xiAnnularMeshEvent i r)
      exact he ▸ ha
    · rintro ⟨rfl, ha⟩
      refine ⟨ha, i, r, rfl, le_rfl, ?_⟩
      change r < countThrough u i t
      exact hr.symm ▸ Nat.lt_succ_self r
  rw [xiTruncatedAnnularGraphicalPrefix_advance u M n h, ← xiAnnularGraphicalColour_meshEvent]
  by_cases he : xiAnnularEventVisible u n e
  · have hS : xiAnnularCutoffEvents u M n t \ xiAnnularCutoffEvents u M n s = {e} := by
      ext a
      rw [hmem, Finset.mem_singleton, and_iff_left he]
    rw [hS, sort_singleton]
    rfl
  · have hS : xiAnnularCutoffEvents u M n t \ xiAnnularCutoffEvents u M n s = ∅ := by
      ext a
      simp only [hmem, he, and_false, Finset.notMem_empty]
    rw [hS, sort_empty, List.foldl_nil]
    exact (effective_update_eq_self_of_not_visible u _ i r he).symm

private theorem meshPrevious_le_of_mono {k : ℕ} (t : Fin k → ℝ≥0) (ht : Monotone t) (j : Fin k) :
    meshPrevious t j ≤ t j := by
  cases k with
  | zero => exact j.elim0
  | succ k =>
    refine Fin.cases (zero_le : 0 ≤ t 0) (fun i => ?_) j
    change (Fin.cons 0 t : Fin (k + 2) → ℝ≥0) i.succ.castSucc ≤ t i.succ
    rw [← Fin.succ_castSucc, Fin.cons_succ]
    exact ht (Fin.castSucc_le_succ i)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiTruncatedAnnularGraphicalPrefix_mesh_word {M n k : ℕ}
    (u : XiAnnularGraphicalInput) (t : Fin k → ℝ≥0) (ht : Monotone t)
    (w : Fin k → Option (XiAnnularMeshSource M n))
    (hw : xiAnnularMeshArray u t = poissonGoodWordCounts w)
    (h0 : ∀ i : XiAnnularMeshSource M n,
      poissonClockRightContinuous (xiAnnularMeshSourceInput u i).1 0 = 0) (j : Fin k) :
    xiTruncatedAnnularGraphicalPrefix u n M (t j) =
      xiMeshReadPrefix n (xiAnnularMeshColourWord w (fun a =>
        (xiAnnularMeshSourceInput u (poissonGoodWordSourceIndex w a).1).2
          (poissonGoodWordSourceIndex w a).2)) j := by
  classical
  let v := xiAnnularMeshColourWord w (fun a =>
    (xiAnnularMeshSourceInput u (poissonGoodWordSourceIndex w a).1).2
      (poissonGoodWordSourceIndex w a).2)
  have hd (j : Fin k) (i : XiAnnularMeshSource M n) :
      countThrough u i (t j) - countThrough u i (meshPrevious t j) =
        if w j = some i then 1 else 0 := by
    have he := congrFun (congrFun hw j) i
    change countThrough u i (t j) -
      meshPrevious (fun a => countThrough u i (t a)) j = _ at he
    rw [← meshPrevious_time_count t (countThrough u i) (h0 i)] at he
    exact he
  have hstep (i : Fin k) :
      xiTruncatedAnnularGraphicalPrefix u n M (t i) =
        xiLeastCoagulate (xiTruncatedAnnularGraphicalPrefix u n M (meshPrevious t i)) (v i) := by
    have hle := meshPrevious_le_of_mono t ht i
    cases hi : w i with
    | none =>
      rw [cutoffPrefix_eq_of_zero_increment u M n hle (fun a => by simp [hd, hi])]
      simpa [v, xiAnnularMeshColourWord, hi] using
        (xiLeastCoagulate_zero (xiTruncatedAnnularGraphicalPrefix u n M (meshPrevious t i))).symm
    | some a =>
      rw [cutoffPrefix_eq_of_one_increment u a hle (fun b => by simp [hd, hi, eq_comm])]
      congr 1
      let ai : {j // (w j).isSome} := ⟨i, by simp [hi]⟩
      have hidx := xiAnnularMeshSourceIndex_eq_clock u t ht w hw h0 ai
      have ha : (w ai).get ai.property = a := by simp [ai, hi]
      have hev : v i = (xiAnnularMeshSourceInput u a).2 (countThrough u a (meshPrevious t i)) := by
        unfold v xiAnnularMeshColourWord
        rw [dite_eq_left ai.property]
        change (xiAnnularMeshSourceInput u ((w ai).get ai.property)).2
          (poissonGoodWordSourceIndex w ai).2 = _
        rw [hidx, ha]
        rfl
      exact hev.symm
  have hz : xiTruncatedAnnularGraphicalPrefix u n M 0 = ⊥ := by
    have he : xiAnnularCutoffEvents u M n 0 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨_, i, j, _, hj⟩ := (mem_xiAnnularCutoffEvents_iff u M n 0 e).mp he
      exact (Nat.not_lt_zero _) (h0 i ▸ hj)
    change ((xiAnnularCutoffEvents u M n 0).sort _).foldl _ _ = _
    rw [he, sort_empty]
    rfl
  change xiTruncatedAnnularGraphicalPrefix u n M (t j) = xiMeshReadPrefix n v j
  cases k with
  | zero => exact j.elim0
  | succ k =>
    induction j using Fin.induction with
    | zero =>
      rw [hstep 0, xiMeshReadPrefix_recur]
      change xiLeastCoagulate (xiTruncatedAnnularGraphicalPrefix u n M 0) _ = _
      rw [hz]
      rfl
    | succ j ih =>
      rw [hstep j.succ, xiMeshReadPrefix_recur]
      unfold meshPrevious
      rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ, ih]

end Rhone.Coalescent.ExchangeablePartition
