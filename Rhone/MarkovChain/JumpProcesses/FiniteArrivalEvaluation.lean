/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.FiniteArrivalPath

/-! # Values of finite arrival paths between jumps -/

@[expose] public section

namespace Rhone.MarkovChain

open External.RandomTrees.Skorokhod

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem timeMeshStep_eq_of_rank {n : ℕ} {l u : ℝ} {S : Type*}
    (a : Fin (n + 1) → Set.Icc l u) (ha₀ : (a 0 : ℝ) = l) (z : Fin (n + 1) → S)
    (t : Set.Icc l u) (i : Fin (n + 1)) (hi : a i ≤ t)
    (hafter : ∀ j, i < j → t < a j) :
    timeMeshStep a ha₀ z t = z i := by
  unfold timeMeshStep
  congr 1
  apply le_antisymm
  · apply Finset.max'_le
    intro j hj
    exact le_of_not_gt (fun h => (hafter j h).not_ge (Finset.mem_filter.mp hj).2)
  · exact Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem finiteArrivalPiece_apply_of_rank {k : ℕ} {T : ℝ} {S : Type*} [TopologicalSpace S]
    (hT : 0 < T) {a : Fin k → WithTop ℝ} (z : Fin (k + 1) → S)
    {n : Fin (k + 1)} (hn : ValidArrivalPrefix T a n)
    {t : Set.Icc (0 : ℝ) T} (ht : (t : ℝ) < T) (p : Fin (n.val + 1))
    (hp : ∀ i : Fin n.val, arrivalPrefixTimes T a n i ≤ (t : ℝ) ↔ i.val < p.val) :
    finiteArrivalPiece hT a z n hn t =
      z (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ n.isLt)) p) := by
    let A := arrivalTimeMesh (arrivalPrefixTimes T a n) hT hn.2.1 hn.2.2
    change timeMeshStep A.val A.property.2.1 (arrivalPrefixMarks T a z n) t = _
    have hle : A.val p.castSucc ≤ t := by
      change horizonTimes T (arrivalPrefixTimes T a n) p.castSucc ≤ (t : ℝ)
      induction p using Fin.cases with
      | zero => exact t.property.1
      | succ i =>
        change horizonTimes T (arrivalPrefixTimes T a n) i.castSucc.succ ≤ (t : ℝ)
        simpa only [horizonTimes, Fin.cases_succ, Fin.lastCases_castSucc] using
          (hp i).mpr (Nat.lt_succ_self i.val)
    have hafter (q : Fin (n.val + 2)) (hq : p.castSucc < q) : t < A.val q := by
      induction q using Fin.lastCases with
      | last =>
        change (t : ℝ) < (A.val (Fin.last (n.val + 1)) : ℝ)
        exact lt_of_lt_of_eq ht A.property.2.2.symm
      | cast q =>
        induction q using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ hq).elim
        | succ i =>
          change (t : ℝ) < horizonTimes T (arrivalPrefixTimes T a n) i.castSucc.succ
          have h : ¬ i.val < p.val := by
            change p.val < i.val + 1 at hq
            omega
          simpa only [horizonTimes, Fin.cases_succ, Fin.lastCases_castSucc] using
            lt_of_not_ge (fun hle => h ((hp i).mp hle))
    rw [timeMeshStep_eq_of_rank _ _ _ _ _ hle hafter]
    simp only [arrivalPrefixMarks, Fin.lastCases_castSucc]

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem finiteArrivalPiece_apply_at_horizon {k : ℕ} {T : ℝ} {S : Type*} [TopologicalSpace S]
    (hT : 0 < T) {a : Fin k → WithTop ℝ} (z : Fin (k + 1) → S)
    {n : Fin (k + 1)} (hn : ValidArrivalPrefix T a n) :
    finiteArrivalPiece hT a z n hn ⟨T, hT.le, le_rfl⟩ =
      if h : n.val < k then
        if a ⟨n.val, h⟩ = (T : WithTop ℝ) then z ⟨n.val + 1, Nat.succ_lt_succ h⟩ else z n
      else z n := by
  classical
  let A := arrivalTimeMesh (arrivalPrefixTimes T a n) hT hn.2.1 hn.2.2
  change timeMeshStep A.val A.property.2.1 (arrivalPrefixMarks T a z n) ⟨T, hT.le, le_rfl⟩ = _
  rw [timeMeshStep_eq_of_rank _ _ _ _ (Fin.last _) (A.val _).property.2]
  · simp only [arrivalPrefixMarks, Fin.lastCases_last]
  · exact fun j hj => (Fin.not_lt.mpr (Fin.le_last j) hj).elim

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem finiteArrivalPath_apply_of_latest {k : ℕ} {T : ℝ} {S : Type*} [TopologicalSpace S]
    (hT : 0 < T) {a : Fin k → WithTop ℝ} (z : Fin (k + 1) → S)
    (ha : Monotone a) (h0 : ∀ i, 0 < a i)
    (hstrict : ∀ i j, i < j → a j ≠ ⊤ → a i < a j)
    (t : Set.Icc (0 : ℝ) T) (p : Fin (k + 1))
    (hp : ∀ i : Fin k, a i ≤ ((t : ℝ) : WithTop ℝ) ↔ i.val < p.val) :
    finiteArrivalPath hT a z t = z p := by
  classical
  obtain ⟨r, hr, hprefix⟩ := exists_arrival_prefix (T := (T : WithTop ℝ)) ha
  let n : Fin (k + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
  have hn : ValidArrivalPrefix T a n := validArrivalPrefix_of_monotone h0 hstrict hprefix
  rw [finiteArrivalPath_eq_piece hT z hn]
  rcases t.property.2.lt_or_eq with ht | ht
  · have hpn : p.val ≤ n.val := by
      by_contra! h
      let i : Fin k := ⟨n.val, h.trans_le (Nat.le_of_lt_succ p.isLt)⟩
      have hi : a i ≤ ((t : ℝ) : WithTop ℝ) := (hp i).2 h
      exact (lt_irrefl _) ((hn.1 i).1 (hi.trans_lt (WithTop.coe_lt_coe.mpr ht)))
    let j : Fin (n.val + 1) := ⟨p.val, Nat.lt_succ_of_le hpn⟩
    have hj (i : Fin n.val) :
        arrivalPrefixTimes T a n i ≤ (t : ℝ) ↔ i.val < j.val := by
      let i' : Fin k := Fin.castLE hr i
      have htop : a i' ≠ ⊤ := ne_of_lt (((hn.1 i').2 i.isLt).trans_le le_top)
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp htop
      have he : arrivalPrefixTimes T a n i = s := by
        change (a i').untopD T = s
        rw [← hs, WithTop.untopD_coe]
      rw [he, ← WithTop.coe_le_coe, hs]
      exact hp i'
    rw [finiteArrivalPiece_apply_of_rank hT z hn ht j hj]
    rfl
  · obtain rfl : t = ⟨T, hT.le, le_rfl⟩ := Subtype.ext ht
    rw [finiteArrivalPiece_apply_at_horizon]
    have hnp : n.val ≤ p.val := by
      by_contra! h
      let i : Fin k := ⟨p.val, h.trans_le hr⟩
      have hi : a i < (T : WithTop ℝ) := (hn.1 i).2 h
      exact (lt_irrefl _) ((hp i).1 hi.le)
    by_cases hnk : n.val < k
    · let i : Fin k := ⟨n.val, hnk⟩
      rw [dite_eq_left hnk]
      by_cases hi : a i = (T : WithTop ℝ)
      · rw [ite_eq_left hi]
        have hip : n.val < p.val := (hp i).1 hi.le
        have hup : p.val ≤ n.val + 1 := by
          by_contra! h
          let j : Fin k := ⟨n.val + 1, h.trans_le (Nat.le_of_lt_succ p.isLt)⟩
          have hj : a j ≤ (T : WithTop ℝ) := (hp j).2 h
          have hjtop : a j ≠ ⊤ := ne_of_lt (hj.trans_lt (WithTop.coe_lt_top _))
          exact ((hstrict i j (Nat.lt_succ_self _) hjtop).trans_le hj).ne hi
        congr 1
        apply Fin.ext
        change n.val + 1 = p.val
        exact le_antisymm (Nat.succ_le_of_lt hip) hup
      · rw [ite_eq_right hi]
        have hpn : p.val ≤ n.val := by
          by_contra! h
          have hle : a i ≤ (T : WithTop ℝ) := (hp i).2 h
          exact (lt_irrefl _) ((hn.1 i).1 (lt_of_le_of_ne hle hi))
        exact congrArg z (Fin.ext (le_antisymm hnp hpn))
    · rw [dite_eq_right hnk]
      exact congrArg z (Fin.ext (le_antisymm hnp ((Nat.le_of_lt_succ p.isLt).trans
        (Nat.le_of_not_lt hnk))))

end Rhone.MarkovChain
