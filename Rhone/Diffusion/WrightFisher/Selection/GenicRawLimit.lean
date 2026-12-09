/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.GenicPathLimit
public import Rhone.Diffusion.PathSpace.HalfLineWFWeakLimit

/-! # Raw generation paths under weak genic selection converge in half-line J1 -/

@[expose] public section

namespace Rhone.Diffusion
open Filter Topology MeasureTheory Rhone.MarkovChain
open scoped NNReal ENNReal BoundedContinuousFunction

noncomputable local instance : MetricSpace (HalfLineCadlag ℝ) := averagedHalfLineMetric ℝ
noncomputable local instance : TopologicalSpace (HalfLineCadlag ℝ) :=
  (averagedHalfLineMetric ℝ).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
noncomputable local instance : MeasurableSpace (HalfLineCadlag ℝ) :=
  @borel _ (averagedHalfLineTopology ℝ)
local instance : BorelSpace (HalfLineCadlag ℝ) :=
  ⟨congrArg (@borel (HalfLineCadlag ℝ)) (averagedHalfLineMetric_topology ℝ).symm⟩

theorem wfGenic_eventually_small_maxJump (σ : ℝ) (i : ∀ N : ℕ, Fin (N+1)) {T ε η : ℝ}
    (hT : 0 ≤ T) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, (wfSelectedChain N (σ/N)).pathLaw (i N)
      {ω | ∃ k ≤ ⌊(N:ℝ)*T⌋₊, ε ≤ |((ω (k+1):ℕ):ℝ)/N-((ω k:ℕ):ℝ)/N|} ≤ ENNReal.ofReal η := by
  let c := Real.exp |σ|
  have hc : 0 < c := Real.exp_pos _
  filter_upwards [eventually_ge_atTop 1,wfChain_eventually_small_maxJump i hT hε (div_pos hη hc)] with N hN h
  refine (wfWeak_full_pathLaw_le hN σ (i N) _).trans ?_
  rw [Measure.smul_apply,smul_eq_mul]
  calc
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal (η/c) := mul_le_mul_right h _
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_mul hc.le,mul_comm c _,div_mul_cancel₀ _ hc.ne']

theorem wfGenic_halfLineJ1_pathLaw_tendsto (σ : ℝ) (i : ∀ N : ℕ, Fin (N+1)) {x : ℝ}
    (hx : Tendsto (fun N : ℕ => ((i N:ℕ):ℝ)/N) atTop (𝓝 x))
    {P : ProbabilityMeasure C(ℝ≥0,ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw σ 0 0 x P) :
    Tendsto (fun N => countChain_halfLineJ1_pathLaw N (wfSelectedChain N (σ/N)) (i N)) atTop
      (𝓝 (continuousLaw_halfLineJ1 P)) := by
  apply countChain_halfLineJ1_of_interpolated _ i (fun hT hε hη => wfGenic_eventually_small_maxJump σ i hT hε hη)
  intro G
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    (wfGenic_interpolatedPathLaw_tendsto σ i hx hP) G
  exact h.congr (fun N => integral_chainPathLaw _ _ _ _ G.continuous)

end Rhone.Diffusion
