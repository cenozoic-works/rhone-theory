/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.PathConvergence.SkorokhodModulusCompactness
public import Rhone.MarkovChain.PathConvergence.HalfLineJ1LogWindows
public import Rhone.MarkovChain.PathConvergence.HalfLineJ1LimitGluing

/-! # From compact-window containment to half-line tightness -/

@[expose] public section

namespace Rhone.MarkovChain
open External.RandomTrees.Skorokhod Filter Topology MeasureTheory
open scoped ENNReal

theorem isCompact_closure_averagedHalfLine_of_compact_restrictions
    {E : Type*} [MetricSpace E] (F : Set (HalfLineCadlag E))
    (K : ∀ j : ℕ, Set (D (windowEnd j) E)) (hK : ∀ j, IsCompact (K j))
    (hF : ∀ p ∈ F, ∀ j, p.restrict (windowEnd j) ∈ K j) :
    @IsCompact _ (averagedHalfLineTopology E) (@closure _ (averagedHalfLineTopology E) F) := by
  classical
  let M := averagedLogHalfLineMetric E
  let : MetricSpace (HalfLineCadlag E) := M
  let : UniformSpace (HalfLineCadlag E) := M.toPseudoMetricSpace.toUniformSpace
  let : TopologicalSpace (HalfLineCadlag E) := M.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have htop := averagedLogHalfLineUniformity_topology E
  change @IsCompact _ (averagedHalfLineTopology E) (@closure _ (averagedHalfLineTopology E) F)
  rw [← htop]
  apply IsSeqCompact.isCompact
  intro p hp
  have hex (n : ℕ) : ∃ q ∈ F, dist (p n) q < 1/((n : ℝ)+1) :=
    @Metric.mem_closure_iff _ M.toPseudoMetricSpace F (p n) |>.mp (hp n) _ (by positivity)
  choose f hf hclose using hex
  let X := (j : ℕ) → K j
  let : ∀ j, CompactSpace (K j) := fun j => isCompact_iff_compactSpace.mp (hK j)
  let x (n : ℕ) : X := fun j => ⟨(f n).restrict (windowEnd j),hF (f n) (hf n) j⟩
  obtain ⟨y,k,hk,hy⟩ := CompactSpace.tendsto_subseq x
  have hy' (j : ℕ) : Tendsto (fun n => (f (k n)).restrict (windowEnd j)) atTop
      (𝓝 ((y j).val)) :=
    by
      have hc : Continuous (fun z : X => (z j).val) :=
        continuous_subtype_val.comp (continuous_apply j : Continuous (fun z : X => z j))
      exact hc.continuousAt.tendsto.comp hy
  obtain ⟨g,hg⟩ := exists_tendsto_averagedHalfLine_of_unbounded_compactCut_limits (f ∘ k) (by
    intro j
    have hgt : windowEnd j < windowEnd (j+1) := by unfold windowEnd; push_cast; linarith
    exact ⟨windowEnd (j+1),hgt,(y (j+1)).val,hy' (j+1)⟩)
  have hg' := averagedLogHalfLine_tendsto_iff.mpr hg
  refine ⟨g,?_ ,k,hk,?_⟩
  · exact seqClosure_subset_closure ⟨f ∘ k,fun n => hf (k n),hg'⟩
  · apply (@tendsto_iff_dist_tendsto_zero _ _ M.toPseudoMetricSpace _ _ _).mpr
    have h₁ : Tendsto (fun n => 1 / ((k n : ℝ)+1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hk.tendsto_atTop
    have h₂ := (@tendsto_iff_dist_tendsto_zero _ _ M.toPseudoMetricSpace _ _ _).mp hg'
    apply squeeze_zero (fun _ => @dist_nonneg _ M.toPseudoMetricSpace _ _) _ (by
      simpa only [add_zero] using h₁.add h₂)
    intro n
    exact (@dist_triangle _ M.toPseudoMetricSpace (p (k n)) (f (k n)) g).trans
      (add_le_add_left (hclose (k n)).le _)

theorem isTight_averagedHalfLine_of_compact_restriction_bounds
    {E : Type*} [MetricSpace E] [MeasurableSpace (HalfLineCadlag E)]
    (M : Set (Measure (HalfLineCadlag E)))
    (h : ∀ j : ℕ, ∀ η : ℝ≥0∞, 0 < η → ∃ K : Set (D (windowEnd j) E), IsCompact K ∧
      ∀ μ ∈ M, μ {p : HalfLineCadlag E | p.restrict (windowEnd j) ∈ K}ᶜ ≤ η) :
    @IsTightMeasureSet (HalfLineCadlag E) _ (averagedHalfLineTopology E) M := by
  let : TopologicalSpace (HalfLineCadlag E) := averagedHalfLineTopology E
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro η hη
  let ζ := min η 1
  have hζ : 0 < ζ := lt_min hη zero_lt_one
  let r : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  have hr : 0 < r := by simp [r]
  let b (j : ℕ) := (ζ*r)*r^j
  have hb (j : ℕ) : 0 < b j := by positivity
  choose K hK hμ using fun j => h j (b j) (hb j)
  let A (j : ℕ) := {p : HalfLineCadlag E | p.restrict (windowEnd j) ∈ K j}
  let F := ⋂ j, A j
  have hF : ∀ p ∈ F, ∀ j, p.restrict (windowEnd j) ∈ K j :=
    fun _ hp => Set.mem_iInter.mp hp
  refine ⟨closure F,isCompact_closure_averagedHalfLine_of_compact_restrictions F K hK hF,fun μ hμM => ?_⟩
  have hsum : ∑' j, b j = ζ := by
    have hcancel : r * 2 = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
    have hrSum : ∑' j : ℕ, r ^ j = 2 := ENNReal.tsum_geometric_two
    rw [show (∑' j, b j) = (ζ*r)*∑' j : ℕ, r^j from ENNReal.tsum_mul_left,
      hrSum,mul_assoc,hcancel,mul_one]
  have hcomp : Fᶜ = ⋃ j, (A j)ᶜ := Set.compl_iInter A
  calc
    μ (closure F)ᶜ ≤ μ Fᶜ := measure_mono (Set.compl_subset_compl.2 subset_closure)
    _ = μ (⋃ j, (A j)ᶜ) := by rw [hcomp]
    _ ≤ ∑' j, μ (A j)ᶜ := measure_iUnion_le _
    _ ≤ ∑' j, b j := ENNReal.tsum_le_tsum fun j => hμ j μ hμM
    _ = ζ := hsum
    _ ≤ η := min_le_left _ _

theorem isTight_averagedHalfLine_of_compactContainment_separatedMeshOscillation
    {E : Type*} [MetricSpace E] [CompleteSpace E] [MeasurableSpace (HalfLineCadlag E)]
    (M : Set (Measure (HalfLineCadlag E)))
    (hcontain : ∀ j : ℕ, ∀ η : ℝ≥0∞, 0 < η → ∃ B : Set E, IsCompact B ∧
      ∀ μ ∈ M, μ {p : HalfLineCadlag E | ∀ t, p.restrict (windowEnd j) t ∈ B}ᶜ ≤ η)
    (hmesh : ∀ j : ℕ, ∀ ε > 0, ∀ η : ℝ≥0∞, 0 < η → ∃ δ > 0,
      ∀ μ ∈ M, μ {p | separatedMeshOscillationBound (p.restrict (windowEnd j)) δ ε}ᶜ ≤ η) :
    @IsTightMeasureSet (HalfLineCadlag E) _ (averagedHalfLineTopology E) M := by
  apply isTight_averagedHalfLine_of_compact_restriction_bounds M
  intro j η hη
  exact exists_compact_of_compactContainment_separatedMeshOscillation (windowEnd_pos j).le
    (fun p : HalfLineCadlag E => p.restrict (windowEnd j)) M (hcontain j) (hmesh j) η hη

end Rhone.MarkovChain
