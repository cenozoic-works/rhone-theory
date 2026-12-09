/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.ProcessConstruction.CountableProjectiveExtension
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Projective probability laws of compact-state coordinates -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace Rhone.Probability

variable {K S : Type*} [Nonempty K] [Nonempty S] [MetricSpace S] [CompactSpace S]
  [MeasurableSpace S] [BorelSpace S]

theorem exists_projectiveLimit_of_compactState
    (P : ∀ J : Finset K, Measure (J → S))
    [∀ J, IsProbabilityMeasure (P J)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : K => S) P) :
    ∃! L : Measure (K → S), IsProjectiveLimit (α := fun _ : K => S) L P := by
  classical
  refine exists_projectiveLimit_of_sequenceLaws P hP fun e => ?_
  let E (n : ℕ) : Finset K := (Finset.range n).image e
  let lift (n : ℕ) (p : E n → S) (i : ℕ) : S :=
    if hi : e i ∈ E n then p ⟨e i, hi⟩ else Classical.choice ‹Nonempty S›
  have hLift (n : ℕ) : Continuous (lift n) := by
    refine continuous_pi fun i => ?_
    by_cases hi : e i ∈ E n
    · simpa only [lift, dite_eq_left hi] using
        (continuous_apply (⟨e i, hi⟩ : E n) : Continuous fun p : E n → S => p ⟨e i, hi⟩)
    · simpa only [lift, dite_eq_right hi] using
        (continuous_const : Continuous fun _ : E n → S => Classical.choice ‹Nonempty S›)
  let F (n : ℕ) : ProbabilityMeasure (ℕ → S) := ProbabilityMeasure.map
    (⟨P (E n), inferInstance⟩ : ProbabilityMeasure (E n → S)) (lift n)
  obtain ⟨L, _, hL⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := F)
    (by simp : Filter.map F atTop ≤ 𝓟 Set.univ)
  refine ⟨L, fun J j hj => ?_⟩
  let read (p : ℕ → S) (i : J) : S := p (j i)
  have hRead : Continuous read := continuous_pi fun i => continuous_apply (j i)
  let Q : ProbabilityMeasure (J → S) := ⟨P J, inferInstance⟩
  have hFinite (n : ℕ) (hn : ∀ i : J, j i < n) : (F n).map read = Q := by
    have hJE : J ⊆ E n := by
      intro k hk
      exact Finset.mem_image.mpr ⟨j ⟨k, hk⟩, Finset.mem_range.mpr (hn ⟨k, hk⟩), hj ⟨k, hk⟩⟩
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change ((P (E n)).map (lift n)).map read = P J
    rw [Measure.map_map hRead.measurable (hLift n).measurable]
    have hre : read ∘ lift n = Finset.restrict₂ (π := fun _ : K => S) hJE := by
      funext p i
      have hmem : e (j i) ∈ E n := (hj i).symm ▸ hJE i.property
      simp only [Function.comp_apply, read, lift, dite_eq_left hmem]
      exact congrArg p (Subtype.ext (hj i))
    rw [hre, ← hP (E n) J hJE]
  have hEventually : ∀ᶠ n : ℕ in atTop, (F n).map read = Q := by
    filter_upwards [eventually_ge_atTop ((Finset.univ : Finset J).sup j + 1)]
      with n hn
    apply hFinite
    intro i
    exact lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := j) (Finset.mem_univ i))) hn
  have hMap := hL.continuousAt_comp (ProbabilityMeasure.continuous_map hRead).continuousAt
  have hEq : L.map read = Q := by
    have hc := (hMap.congrFun hEventually).clusterPt
    rw [Filter.map_const] at hc
    exact (specializes_iff_eq.mp (specializes_iff_clusterPt.mpr hc)).symm
  exact (ProbabilityMeasure.toMeasure_map _).symm.trans
    (congrArg (fun Q : ProbabilityMeasure (J → S) => (Q : Measure (J → S))) hEq)

end Rhone.Probability
