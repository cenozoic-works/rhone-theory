/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.FiniteRatePathLaw
public import Mathlib.Topology.Instances.Rat

/-! # A measurable first-destination event on a finite-state compact path -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory External.RandomTrees.Skorokhod

def firstJumpProbe {T : ℝ} (hT : 0 < T) : Option ℚ → Set.Icc (0 : ℝ) T
  | none => ⟨T, hT.le, le_rfl⟩
  | some q => ⟨max 0 (min (q : ℝ) T), le_max_left _ _,
      max_le hT.le (min_le_right _ _)⟩

private theorem exists_firstJumpProbe_between {T : ℝ} (hT : 0 < T) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ T)
    {b : WithTop ℝ} (hb : (u : WithTop ℝ) < b) :
    ∃ i : Option ℚ, u < (firstJumpProbe hT i : ℝ) ∧
      (firstJumpProbe hT i : ℝ) < v ∧ ((firstJumpProbe hT i : ℝ) : WithTop ℝ) < b := by
  have hrat (s : ℝ) (hs : u < s) (hsv : s ≤ v) :
      ∃ q : ℚ, u < (firstJumpProbe hT (some q) : ℝ) ∧
        (firstJumpProbe hT (some q) : ℝ) < s := by
    obtain ⟨q, hqu, hqs⟩ := exists_rat_btwn hs
    refine ⟨q, ?_⟩
    change u < max 0 (min (q : ℝ) T) ∧ max 0 (min (q : ℝ) T) < s
    rw [min_eq_left (hqs.le.trans (hsv.trans hv)), max_eq_right (hu.trans hqu.le)]
    exact ⟨hqu, hqs⟩
  by_cases ht : b = ⊤
  · obtain ⟨q, hqu, hqv⟩ := hrat v huv le_rfl
    exact ⟨some q, hqu, hqv, ht.symm ▸ WithTop.coe_lt_top _⟩
  · obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp ht
    have hz' : u < z := WithTop.coe_lt_coe.mp (hz ▸ hb)
    obtain ⟨q, hqu, hqv⟩ := hrat (min z v) (lt_min hz' huv) (min_le_right _ _)
    exact ⟨some q, hqu, hqv.trans_le (min_le_right _ _),
      hz.symm ▸ WithTop.coe_lt_coe.mpr (hqv.trans_le (min_le_left _ _))⟩

def firstDestinationEvent {S : Type*} [TopologicalSpace S] {T : ℝ}
    (hT : 0 < T) (x y : S) : Set (D T S) :=
  {p | ∃ i : Option ℚ, p (firstJumpProbe hT i) = y ∧
    ∀ j : Option ℚ, firstJumpProbe hT j < firstJumpProbe hT i →
      p (firstJumpProbe hT j) = x ∨ p (firstJumpProbe hT j) = y}

theorem measurableSet_firstDestinationEvent {S : Type*} [Finite S] [MetricSpace S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {T : ℝ}
    [MeasurableSpace (D T S)] [BorelSpace (D T S)] (hT : 0 < T) (x y : S) :
    MeasurableSet (firstDestinationEvent hT x y) := by
  unfold firstDestinationEvent
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro i
  have hy : MeasurableSet {p : D T S | p (firstJumpProbe hT i) = y} :=
    (measurable_skorokhod_eval_finite _) (measurableSet_singleton y)
  have h : MeasurableSet {p : D T S | ∀ j : Option ℚ,
      firstJumpProbe hT j < firstJumpProbe hT i →
        p (firstJumpProbe hT j) = x ∨ p (firstJumpProbe hT j) = y} := by
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    by_cases hj : firstJumpProbe hT j < firstJumpProbe hT i
    · simp only [hj, true_implies, Set.ofPred_or]
      exact ((measurable_skorokhod_eval_finite _) (measurableSet_singleton x)).union
        ((measurable_skorokhod_eval_finite _) (measurableSet_singleton y))
    · simp [hj]
  exact hy.inter h

theorem mem_firstDestinationEvent_iff_of_initial_intervals {S : Type*}
    [TopologicalSpace S] {T : ℝ} (hT : 0 < T)
    {x y z : S} (hxy : x ≠ y) (p : D T S) (a b : WithTop ℝ)
    (ha : 0 ≤ a) (hab : a ≠ ⊤ → a < b) (hz : a ≠ ⊤ → z ≠ x)
    (hFirst : ∀ t : Set.Icc (0 : ℝ) T, ((t : ℝ) : WithTop ℝ) < a → p t = x)
    (hSecond : ∀ t : Set.Icc (0 : ℝ) T, a ≤ ((t : ℝ) : WithTop ℝ) →
      ((t : ℝ) : WithTop ℝ) < b → p t = z) :
    p ∈ firstDestinationEvent hT x y ↔ z = y ∧ a ≤ (T : WithTop ℝ) := by
  constructor
  · rintro ⟨i, hi, hj⟩
    let t := firstJumpProbe hT i
    have hle : a ≤ ((t : ℝ) : WithTop ℝ) := by
      by_contra h
      exact hxy ((hFirst t (lt_of_not_ge h)).symm.trans hi)
    have hfin : a ≠ ⊤ := (hle.trans_lt (WithTop.coe_lt_top _)).ne
    refine ⟨?_, hle.trans (WithTop.coe_le_coe.mpr t.property.2)⟩
    by_contra hzy
    have hbt : b ≤ ((t : ℝ) : WithTop ℝ) := by
      by_contra h
      exact hzy ((hSecond t hle (lt_of_not_ge h)).symm.trans hi)
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hau : (u : WithTop ℝ) < b := hu ▸ hab hfin
    have h0 : 0 ≤ u := WithTop.coe_le_coe.mp (hu ▸ ha)
    have hut : u < (t : ℝ) := WithTop.coe_lt_coe.mp (hau.trans_le hbt)
    obtain ⟨j, hj₀, hj₁, hjb⟩ := exists_firstJumpProbe_between hT h0 hut t.property.2 hau
    have hstate := hSecond (firstJumpProbe hT j)
      (hu.symm ▸ WithTop.coe_le_coe.mpr hj₀.le) hjb
    rcases hj j hj₁ with h | h
    · exact hz hfin (hstate.symm.trans h)
    · exact hzy (hstate.symm.trans h)
  · rintro ⟨rfl, hle⟩
    have hfin : a ≠ ⊤ := (hle.trans_lt (WithTop.coe_lt_top _)).ne
    have hab' := hab hfin
    have hex : ∃ i : Option ℚ, a ≤ ((firstJumpProbe hT i : ℝ) : WithTop ℝ) ∧
        ((firstJumpProbe hT i : ℝ) : WithTop ℝ) < b := by
      rcases lt_or_eq_of_le hle with hlt | heq
      · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hfin
        obtain ⟨i, hi₀, _, hi₁⟩ := exists_firstJumpProbe_between hT
          (WithTop.coe_le_coe.mp (hu ▸ ha)) (WithTop.coe_lt_coe.mp (hu ▸ hlt)) le_rfl (hu ▸ hab')
        exact ⟨i, hu.symm ▸ WithTop.coe_le_coe.mpr hi₀.le, hi₁⟩
      · exact ⟨none, hle, heq ▸ hab'⟩
    obtain ⟨i, hi₀, hi₁⟩ := hex
    refine ⟨i, hSecond _ hi₀ hi₁, fun j hj => ?_⟩
    by_cases h : ((firstJumpProbe hT j : ℝ) : WithTop ℝ) < a
    · exact Or.inl (hFirst _ h)
    · have hj' : (firstJumpProbe hT j : ℝ) < (firstJumpProbe hT i : ℝ) := hj
      exact Or.inr (hSecond _ (le_of_not_gt h)
        ((WithTop.coe_lt_coe.mpr hj').trans hi₁))

end Rhone.MarkovChain
