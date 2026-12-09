module

public import Rhone.MarkovChain.PathConvergence.HalfLineJ1LogComplete
public import Rhone.MarkovChain.PathConvergence.HalfLineJ1GlobalClocks
public import Rhone.MarkovChain.PathConvergence.HalfLineJ1FlexibleModulus
public import Rhone.MarkovChain.PathConvergence.HalfLineJ1JumpSupport
public import Rhone.Coalescent.ScalingLimits.HalfLineJ1AldousTightness
import all Rhone.MarkovChain.PathConvergence.HalfLineJ1FlexibleModulus

/-! # Half-line Skorokhod J1 topology, compactness, tightness, and jump criteria -/

@[expose] public section

namespace Rhone.Palomar.HalfLineSkorokhodJ1

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Rhone.MarkovChain
open scoped NNReal ENNReal

section FlexibleModulus

/-- Source: ethier_kurtz1986, ch. 3, sec. 6, Thm 6.3, pp. 123–125. -/
theorem isCompact_closure_averagedHalfLine_iff_compactContainment_flexibleMeshOscillation
    {E : Type*} [MetricSpace E] [CompleteSpace E] (F : Set (HalfLineCadlag E)) :
    @IsCompact _ (averagedHalfLineTopology E) (@closure _ (averagedHalfLineTopology E) F) ↔
      (∀ R : ℝ, 0 ≤ R → ∃ B : Set E, IsCompact B ∧
        ∀ p ∈ F, ∀ t : ℝ≥0, (t : ℝ) ≤ R → p.val t ∈ B) ∧
      (∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∃ δ > 0, ∀ p ∈ F,
        ∃ H : ℝ, R < H ∧ H < R + 1 ∧ separatedMeshOscillationBound (p.restrict H) δ ε) :=
  Rhone.MarkovChain.isCompact_closure_averagedHalfLine_iff_compactContainment_flexibleMeshOscillation
    F

/-- Source: ethier_kurtz1986, ch. 3, sec. 7, Thm 7.2, pp. 128–129. -/
theorem isTight_averagedHalfLine_iff_compactContainment_flexibleMeshOscillation
    {E : Type*} [MetricSpace E] [CompleteSpace E] [MeasurableSpace (HalfLineCadlag E)]
    (M : Set (Measure (HalfLineCadlag E))) :
    @IsTightMeasureSet (HalfLineCadlag E) _ (averagedHalfLineTopology E) M ↔
      (∀ R : ℝ, 0 ≤ R → ∀ η : ℝ≥0∞, 0 < η → ∃ B : Set E, IsCompact B ∧
        ∀ μ ∈ M, μ {p : HalfLineCadlag E | ∀ t : ℝ≥0, (t : ℝ) ≤ R → p.val t ∈ B}ᶜ ≤ η) ∧
      (∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∀ η : ℝ≥0∞, 0 < η → ∃ δ > 0,
        ∀ μ ∈ M, μ {p : HalfLineCadlag E |
          ∃ H : ℝ, R < H ∧ H < R + 1 ∧ separatedMeshOscillationBound (p.restrict H) δ ε}ᶜ ≤ η) :=
  Rhone.MarkovChain.isTight_averagedHalfLine_iff_compactContainment_flexibleMeshOscillation M

end FlexibleModulus

end Rhone.Palomar.HalfLineSkorokhodJ1
