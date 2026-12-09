/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.DiscreteStateStopping
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! # Deterministic Markov conditioning from countable-state cylinders -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory Filter Set
open scoped NNReal Function

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Countable S]
  [MeasurableSingletonClass S]

def terminalPointCylinders (X : ℝ≥0 → Ω → S) (s : ℝ≥0) : Set (Set Ω) :=
  {A | ∃ (T : Finset ℝ≥0), s ∈ T ∧ (∀ t ∈ T, t ≤ s) ∧
    ∃ z : ℝ≥0 → S, A = {p | ∀ t ∈ T, X t p = z t}}

omit [MeasurableSpace Ω] [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
theorem isPiSystem_terminalPointCylinders (X : ℝ≥0 → Ω → S) (s : ℝ≥0) :
    IsPiSystem (terminalPointCylinders X s) := by
  classical
  rintro A ⟨T, hsT, hT, z, rfl⟩ B ⟨U, _, hU, y, rfl⟩ ⟨p, hp, hq⟩
  refine ⟨T ∪ U, Finset.mem_union_left _ hsT, ?_, (fun t => X t p), ?_⟩
  · intro t ht
    exact (Finset.mem_union.mp ht).elim (hT t) (hU t)
  · ext w
    constructor
    · rintro ⟨hw, hw'⟩ t ht
      exact (Finset.mem_union.mp ht).elim (fun h => (hw t h).trans (hp t h).symm)
        (fun h => (hw' t h).trans (hq t h).symm)
    · intro hw
      exact ⟨fun t ht => (hw t (Finset.mem_union_left _ ht)).trans (hp t ht),
        fun t ht => (hw t (Finset.mem_union_right _ ht)).trans (hq t ht)⟩

variable [TopologicalSpace S] [TopologicalSpace.MetrizableSpace S] [BorelSpace S]

theorem generateFrom_terminalPointCylinders (X : ℝ≥0 → Ω → S)
    (hX : ∀ t, StronglyMeasurable (X t)) (s : ℝ≥0) :
    (Filtration.natural X hX) s = MeasurableSpace.generateFrom (terminalPointCylinders X s) := by
  classical
  apply le_antisymm
  · change (⨆ u ≤ s, MeasurableSpace.comap (X u) inferInstance) ≤ _
    refine iSup₂_le fun u hu A hA => ?_
    obtain ⟨B, hB, rfl⟩ := hA
    have hPoint (i j : S) :
        {p | X u p = i ∧ X s p = j} ∈ terminalPointCylinders X s ∨
          {p | X u p = i ∧ X s p = j} = ∅ := by
      by_cases he : u = s
      · subst u
        by_cases hij : i = j
        · left
          refine ⟨{s}, Finset.mem_singleton_self _, by simp, (fun _ => i), ?_⟩
          ext p
          simp [hij]
        · right
          ext p
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => hij (h.1.symm.trans h.2)
      · left
        refine ⟨{u, s}, by simp, ?_, (fun t => if t = u then i else j), ?_⟩
        · intro t ht
          rcases Finset.mem_insert.mp ht with rfl | h
          · exact hu
          · exact (Finset.mem_singleton.mp h).le
        · ext p
          simp [show s ≠ u from Ne.symm he, and_comm]
    have hSet : X u ⁻¹' B = ⋃ i : B, ⋃ j : S, {p | X u p = i.val ∧ X s p = j} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨⟨X u p, h⟩, X s p, rfl, rfl⟩, fun ⟨i, _, h, _⟩ => h.symm ▸ i.prop⟩
    rw [hSet]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => by
      rcases hPoint i.val j with h | h
      · exact MeasurableSpace.measurableSet_generateFrom h
      · rw [h]
        exact @MeasurableSet.empty Ω (MeasurableSpace.generateFrom (terminalPointCylinders X s))
  · refine MeasurableSpace.generateFrom_le ?_
    rintro A ⟨T, _, hT, z, rfl⟩
    rw [show {p | ∀ t ∈ T, X t p = z t} = ⋂ t : T, {p | X t.val p = z t.val} by
      ext p
      simp]
    exact MeasurableSet.iInter fun t => by
      have hLe : MeasurableSpace.comap (X t.val) inferInstance ≤ (Filtration.natural X hX) s :=
        le_iSup_of_le t.val (le_iSup_of_le (hT t.val t.prop) le_rfl)
      exact hLe _ ⟨{z t.val}, measurableSet_singleton _, rfl⟩

variable {μ : Measure Ω}
variable (X : ℝ≥0 → Ω → S) (hX : ∀ t, StronglyMeasurable (X t))

include hX in
theorem setIntegral_eq_of_terminalPointCylinders
    (s : ℝ≥0) {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ A ∈ terminalPointCylinders X s, (∫ p in A, f p ∂μ) = ∫ p in A, g p ∂μ)
    {A : Set Ω} (hA : MeasurableSet[(Filtration.natural X hX) s] A) :
    (∫ p in A, f p ∂μ) = ∫ p in A, g p ∂μ := by
  have hU : (∫ p, f p ∂μ) = ∫ p, g p ∂μ := by
    let B (j : S) : Set Ω := {p | X s p = j}
    have hC (j : S) : B j ∈ terminalPointCylinders X s := by
      refine ⟨{s}, Finset.mem_singleton_self _, by simp, (fun _ => j), ?_⟩
      simp [B]
    have hM (j : S) : MeasurableSet (B j) := (hX s).measurable (measurableSet_singleton _)
    have hD : Pairwise (Disjoint on B) := fun i j hij =>
      Set.disjoint_left.mpr fun _ hi hj => hij (hi.symm.trans hj)
    have he : ⋃ j, B j = Set.univ := Set.eq_univ_of_forall fun p =>
      Set.mem_iUnion.mpr ⟨X s p, rfl⟩
    calc
      _ = ∫ p in ⋃ j, B j, f p ∂μ := by rw [he, setIntegral_univ]
      _ = ∫ p in ⋃ j, B j, g p ∂μ := by
        rw [integral_iUnion hM hD hf.integrableOn, integral_iUnion hM hD hg.integrableOn]
        exact tsum_congr fun i => h _ (hC i)
      _ = _ := by rw [he, setIntegral_univ]
  induction A, hA using MeasurableSpace.induction_on_inter
      (generateFrom_terminalPointCylinders X hX s) (isPiSystem_terminalPointCylinders X s) with
  | empty => simp
  | basic A hA => exact h A hA
  | compl A hA ih =>
    have hM := (Filtration.natural X hX).le s _ hA
    rw [setIntegral_compl hM hf, setIntegral_compl hM hg, hU, ih]
  | iUnion U hD hM ih =>
    have hM' := fun i => (Filtration.natural X hX).le s _ (hM i)
    rw [integral_iUnion hM' hD hf.integrableOn, integral_iUnion hM' hD hg.integrableOn]
    exact tsum_congr ih

end Rhone.MarkovChain
