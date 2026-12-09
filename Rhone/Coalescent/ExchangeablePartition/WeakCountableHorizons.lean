/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.Compactness.Lindelof

/-! # Weak convergence on a product from its finite projections -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory Filter Topology TopologicalSpace

theorem tendsto_probabilityMeasure_pi_of_finset_projections
    {H : Type*} {E : H → Type*} [∀ h, TopologicalSpace (E h)]
    [∀ h, PseudoMetrizableSpace (E h)]
    [MeasurableSpace (∀ h, E h)] [OpensMeasurableSpace (∀ h, E h)]
    (μ : ℕ → ProbabilityMeasure (∀ h, E h)) (ν : ProbabilityMeasure (∀ h, E h))
    (K : Set (∀ h, E h)) (hK : ∀ᵐ w ∂(ν : Measure _), w ∈ K)
    (hL : ∀ V : Set (∀ h, E h), IsOpen V → IsLindelof (V ∩ K))
    (hProj : ∀ s : Finset H,
      let : MeasurableSpace (∀ h : s, E h.val) := borel _
      let : BorelSpace (∀ h : s, E h.val) := ⟨rfl⟩
      let f (w : ∀ h, E h) (h : s) := w h.val
      Tendsto (fun n => (μ n).map f) atTop (𝓝 (ν.map f))) :
    Tendsto μ atTop (𝓝 ν) := by
  classical
  apply tendsto_of_forall_isOpen_le_liminf'
  intro V hV
  have hLocal (w : ↥(V ∩ K)) :
      ∃ (s : Finset H) (u : ∀ h, Set (E h)),
        (∀ h ∈ s, IsOpen (u h) ∧ w.val h ∈ u h) ∧ (s : Set H).pi u ⊆ V :=
    isOpen_pi_iff.mp hV w.val w.property.1
  choose J U hU hSub using hLocal
  let C (w : ↥(V ∩ K)) := (J w : Set H).pi (U w)
  have hC (w : ↥(V ∩ K)) : IsOpen (C w) :=
    isOpen_set_pi (J w).finite_toSet fun h hh => (hU w h hh).1
  have hCover : V ∩ K ⊆ ⋃ w, C w := by
    intro w hw
    exact Set.mem_iUnion.mpr ⟨⟨w, hw⟩, fun h hh => (hU ⟨w, hw⟩ h hh).2⟩
  obtain ⟨I, hI, hIC⟩ := (hL V hV).elim_countable_subcover C hC hCover
  let : Countable I := hI.to_subtype
  let B (b : Finset I) := ⋃ w ∈ b, C w.val
  have hUnion : (⋃ w ∈ I, C w) = ⋃ b : Finset I, B b := by
    ext w
    constructor
    · intro hw
      obtain ⟨i, hi, hw⟩ := Set.mem_iUnion₂.mp hw
      exact Set.mem_iUnion.mpr ⟨{⟨i, hi⟩},
        Set.mem_iUnion₂.mpr ⟨⟨i, hi⟩, Finset.mem_singleton_self _, hw⟩⟩
    · intro hw
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hw
      obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp hb
      exact Set.mem_iUnion₂.mpr ⟨i.val, i.property, hi⟩
  have hMono : Monotone B := by
    intro a b hab w hw
    obtain ⟨i, ha, hi⟩ := Set.mem_iUnion₂.mp hw
    exact Set.mem_iUnion₂.mpr ⟨i, hab ha, hi⟩
  have hMeasureV : (ν : Measure _) V = (ν : Measure _) (V ∩ K) := by
    apply measure_congr
    filter_upwards [hK] with w hw
    exact propext ⟨fun hv => ⟨hv, hw⟩, And.left⟩
  rw [hMeasureV]
  refine (measure_mono (hIC.trans_eq hUnion)).trans ?_
  rw [hMono.measure_iUnion]
  apply iSup_le
  intro b
  let s := b.biUnion (fun i => J i.val)
  let : MeasurableSpace (∀ h : s, E h.val) := borel _
  let : BorelSpace (∀ h : s, E h.val) := ⟨rfl⟩
  let f (w : ∀ h, E h) (h : s) := w h.val
  have hF : Continuous f := continuous_pi fun h => continuous_apply h.val
  let e (i : I) (hi : i ∈ b) (h : J i.val) : s :=
    ⟨h.val, Finset.mem_biUnion.mpr ⟨i, hi, h.property⟩⟩
  let W : Set (∀ h : s, E h.val) :=
    ⋃ (i : I) (hi : i ∈ b), ⋂ h : J i.val,
      (fun v : ∀ h : s, E h.val => v (e i hi h)) ⁻¹' U i.val h.val
  have hW : IsOpen W := by
    apply isOpen_iUnion
    intro i
    apply isOpen_iUnion
    intro hi
    apply isOpen_iInter_of_finite
    intro h
    exact ((hU i.val h.val h.property).1).preimage (continuous_apply (e i hi h))
  have hFB : f ⁻¹' W = B b := by
    ext w
    constructor
    · intro hw
      obtain ⟨i, hi, hw⟩ := Set.mem_iUnion₂.mp hw
      refine Set.mem_iUnion₂.mpr ⟨i, hi, ?_⟩
      intro h hh
      exact Set.mem_iInter.mp hw ⟨h, hh⟩
    · intro hw
      obtain ⟨i, hi, hw⟩ := Set.mem_iUnion₂.mp hw
      refine Set.mem_iUnion₂.mpr ⟨i, hi, Set.mem_iInter.mpr ?_⟩
      intro h
      exact hw h.val h.property
  have hLim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hProj s) hW
  change ((ν : Measure _).map f) W ≤
    liminf (fun n => ((μ n : Measure _).map f) W) atTop at hLim
  simp_rw [Measure.map_apply hF.measurable hW.measurableSet, hFB] at hLim
  refine hLim.trans (liminf_le_liminf (Eventually.of_forall fun n => measure_mono ?_))
  intro w hw
  obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp hw
  exact hSub i.val hi

end Rhone.MarkovChain
