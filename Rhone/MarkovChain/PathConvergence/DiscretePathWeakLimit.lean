/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.PathConvergence.DiscretePathLimits
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Weak convergence of finite-state discrete chain paths -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain.FinChain

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal

variable {S : Type*} [Fintype S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [DiscreteMeasurableSpace S] [BorelSpace S]

omit [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S] [BorelSpace S] in
private theorem isClopen_path_prefix (z : ℕ → S) (k : ℕ) :
    IsClopen {ω : ℕ → S | ∀ j ≤ k, ω j = z j} := by
  have he : {ω : ℕ → S | ∀ j ≤ k, ω j = z j} =
      ⋂ j ∈ Finset.range (k + 1), (fun ω : ℕ → S => ω j) ⁻¹' {z j} := by
    ext ω
    simp
  rw [he]
  exact ⟨isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_singleton.preimage (continuous_apply j),
    isOpen_biInter_finset fun j _ => (isOpen_discrete _).preimage (continuous_apply j)⟩

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
def pathProbabilityMeasure (C : FinChain S) (x : S) : ProbabilityMeasure (ℕ → S) :=
  ⟨C.pathLaw x, inferInstance⟩

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem tendsto_pathProbabilityMeasure {ι : Type*} {l : Filter ι}
    (Cs : ι → FinChain S) (D : FinChain S)
    (h : ∀ a b, Tendsto (fun n => (Cs n).P a b) l (𝓝 (D.P a b))) (x : S) :
    Tendsto (fun n => (Cs n).pathProbabilityMeasure x) l (𝓝 (D.pathProbabilityMeasure x)) := by
  let μ (n : ι) := (Cs n).pathProbabilityMeasure x
  let ν := D.pathProbabilityMeasure x
  have hcompact : IsCompact (univ : Set (ProbabilityMeasure (ℕ → S))) := isCompact_univ
  apply hcompact.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun _ => mem_univ _)
  intro ρ _ hρ
  apply ProbabilityMeasure.toMeasure_injective
  apply measure_ext_of_cylinder
  intro k z
  let A : Set (ℕ → S) := {ω | ∀ i ≤ k, ω i = z i}
  have hc : IsClopen A := isClopen_path_prefix z k
  have hcont : Continuous (fun m : ProbabilityMeasure (ℕ → S) => ((m A : ℝ≥0) : ℝ)) := by
    apply continuous_iff_continuousAt.mpr
    intro m
    exact NNReal.continuous_coe.continuousAt.tendsto.comp
      (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto tendsto_id hc)
  have hlimit : Tendsto (fun m : ProbabilityMeasure (ℕ → S) => ((m A : ℝ≥0) : ℝ))
      (Filter.map μ l) (𝓝 (((ν A : ℝ≥0) : ℝ))) := by
    rw [tendsto_map'_iff]
    exact tendsto_pathLaw_real_cylinder Cs D h x z k
  have he := eq_of_nhds_neBot (hρ.map hcont.continuousAt hlimit)
  simpa only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ν, A] using
    congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (NNReal.coe_injective he)

end Rhone.MarkovChain.FinChain
