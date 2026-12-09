/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.Skorokhod.DenseCadlagModification
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.Topology.Order.ProjIcc

/-! # Coordinate-law preservation under interval-valued càdlàg modification -/

@[expose] public section

namespace Rhone.Probability

open MeasureTheory Filter Topology Set

theorem map_eq_of_coordinate_ae_eq {X Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f g : Ω → X → S}
    (hf : Measurable f) (hg : Measurable g) (h : ∀ t, (fun ω => f ω t) =ᵐ[μ] fun ω => g ω t) :
    μ.map f = μ.map g := by
  let M (J : Finset X) : Measure (J → S) := (μ.map f).map J.restrict
  let _ (J : Finset X) : IsFiniteMeasure (M J) := MeasureTheory.Measure.isFiniteMeasure_map _ _
  have h₁ : IsProjectiveLimit (α := fun _ : X => S) (μ.map f) M := fun _ => rfl
  have h₂ : IsProjectiveLimit (α := fun _ : X => S) (μ.map g) M := by
    intro J
    have hr : Measurable (J.restrict : (X → S) → J → S) :=
      Measurable.of_eval fun j => measurable_pi_apply j.1
    have he : J.restrict ∘ g =ᵐ[μ] J.restrict ∘ f := by
      filter_upwards [ae_all_iff.mpr (fun j : J => h j.1)] with ω hω
      exact funext fun j => (hω j).symm
    unfold M
    rw [Measure.map_map hr hg, Measure.map_map hr hf]
    exact Measure.map_congr he
  exact h₁.unique h₂

local notation "I" => Set.Icc (0 : ℝ) 1

variable {X Ω : Type*} [PseudoMetricSpace X] [LinearOrder X] [OrderTopology X]
  [DenselyOrdered X] [NoMaxOrder X] [MeasurableSpace Ω]

noncomputable def denseRightIntervalLimit (d : X → ℕ → X) (f : Ω → X → I)
    (ω : Ω) (t : X) : I :=
  Set.projIcc 0 1 zero_le_one (denseRightLimit d (fun ω t => (f ω t : ℝ)) ω t)

omit [PseudoMetricSpace X] [LinearOrder X] [OrderTopology X] [DenselyOrdered X] [NoMaxOrder X] in
theorem measurable_denseRightIntervalLimit (d : X → ℕ → X) (f : Ω → X → I)
    (hf : Measurable f) :
    Measurable (denseRightIntervalLimit d f) := by
  refine Measurable.of_eval fun t => ?_
  have hm : ∀ u, Measurable (fun ω => (f ω u : ℝ)) :=
    fun u => measurable_subtype_coe.comp ((measurable_pi_apply u).comp hf)
  exact continuous_projIcc.measurable.comp
    ((measurable_pi_apply t).comp (measurable_denseRightLimit d _ hm))

theorem denseRightIntervalLimit_preserves_law {D : Set X} (hD : Dense D)
    (d : X → ℕ → X) (f : Ω → X → I) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hf : Measurable f)
    (hd : ∀ t, Tendsto (d t) atTop (𝓝[Set.Ioi t ∩ D] t))
    (h : ∀ᵐ ω ∂μ, ∀ a b : ℚ, a < b → ∃ n,
      ∀ w, OrderedUpcrossings (fun t => (f ω t : ℝ)) D (a : ℝ) (b : ℝ) w → w.length < n)
    (ht : ∀ t, TendstoInMeasure μ (fun n ω => (f ω (d t n) : ℝ)) atTop (fun ω => (f ω t : ℝ))) :
    (∀ᵐ ω ∂μ, IsCadlag (denseRightIntervalLimit d f ω)) ∧
      μ.map (denseRightIntervalLimit d f) = μ.map f := by
  let g (ω : Ω) (t : X) : ℝ := f ω t
  have hm : ∀ t, Measurable (fun ω => g ω t) :=
    fun t => measurable_subtype_coe.comp ((measurable_pi_apply t).comp hf)
  have h' : ∀ᵐ ω ∂μ, (∀ t ∈ D, g ω t ∈ Set.Icc 0 1) ∧
      ∀ a b : ℚ, a < b → ∃ n,
        ∀ w, OrderedUpcrossings (g ω) D (a : ℝ) (b : ℝ) w → w.length < n :=
    h.mono fun ω hw => ⟨fun t _ => (f ω t).property, hw⟩
  constructor
  · exact (ae_isCadlag_denseRightLimit hD d g μ hd h').mono fun _ hp =>
      hp.continuous_comp continuous_projIcc
  · apply map_eq_of_coordinate_ae_eq μ (measurable_denseRightIntervalLimit d f hf) hf
    intro t
    filter_upwards [ae_eq_denseRightLimit_of_tendstoInMeasure hD d g μ hm hd h' t (ht t)] with ω hω
    change Set.projIcc 0 1 zero_le_one (denseRightLimit d g ω t) = f ω t
    rw [hω, Set.projIcc_of_mem _ (f ω t).property]

theorem exists_law_on_cadlag_subtype {D : Set X} (hD : Dense D)
    (d : X → ℕ → X) (f : Ω → X → I) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hf : Measurable f)
    (hd : ∀ t, Tendsto (d t) atTop (𝓝[Set.Ioi t ∩ D] t))
    (h : ∀ᵐ ω ∂μ, ∀ a b : ℚ, a < b → ∃ n,
      ∀ w, OrderedUpcrossings (fun t => (f ω t : ℝ)) D (a : ℝ) (b : ℝ) w → w.length < n)
    (ht : ∀ t, TendstoInMeasure μ (fun n ω => (f ω (d t n) : ℝ)) atTop (fun ω => (f ω t : ℝ))) :
    ∃ ν : Measure {g : X → I // IsCadlag g}, IsProbabilityMeasure ν ∧
      ν.map Subtype.val = μ.map f := by
  classical
  let g := denseRightIntervalLimit d f
  obtain ⟨ha, hlaw⟩ := denseRightIntervalLimit_preserves_law hD d f μ hf hd h ht
  obtain ⟨N, hN, hNm, hNμ⟩ := exists_measurable_superset_of_null (ae_iff.mp ha)
  let c : X → I := fun _ => ⟨0, by simp⟩
  let G (ω : Ω) : X → I := if ω ∈ N then c else g ω
  have hG : Measurable G :=
    Measurable.ite hNm measurable_const (measurable_denseRightIntervalLimit d f hf)
  have hp (ω : Ω) : IsCadlag (G ω) := by
    by_cases hω : ω ∈ N
    · simpa only [G, ite_eq_left hω] using (IsCadlag.const (c := (⟨0, by simp⟩ : I)))
    · have hg : IsCadlag (g ω) := by
        by_contra h'
        exact hω (hN h')
      simpa only [G, ite_eq_right hω] using hg
  let H (ω : Ω) : {g : X → I // IsCadlag g} := ⟨G ω, hp ω⟩
  have hH : Measurable H := hG.subtype_mk
  refine ⟨μ.map H, (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).mpr inferInstance, ?_⟩
  rw [Measure.map_map measurable_subtype_coe hH]
  change μ.map G = _
  refine (Measure.map_congr ?_).trans hlaw
  filter_upwards [show ∀ᵐ ω ∂μ, ω ∉ N from ae_iff.mpr (by simpa using hNμ)] with ω hω
  simp [G, g, hω]

end Rhone.Probability
