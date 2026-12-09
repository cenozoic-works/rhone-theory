/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.WrightFisher.WeakPathDomination
public import Rhone.Diffusion.PathSpace.CompactStepTightness

/-! # Tightness of the genuine weakly selected Wright--Fisher paths -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Set Topology MarkovChain
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped ENNReal NNReal

theorem tight_of_uniform_measure_domination {I E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    (μ ν : I → Measure E) {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤)
    (h : ∀ i, μ i ≤ c • ν i) (ht : IsTightMeasureSet (range ν)) :
    IsTightMeasureSet (range μ) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at ht ⊢
  intro ε hε
  have he : 0 < ε/c := ENNReal.div_pos hε.ne' hc'
  obtain ⟨K,hK,hM⟩ := ht _ he
  refine ⟨K,hK,?_⟩
  rintro _ ⟨i,rfl⟩
  calc
    _ ≤ (c • ν i) Kᶜ := h i _
    _ = c * ν i Kᶜ := by rw [Measure.smul_apply,smul_eq_mul]
    _ ≤ c * (ε/c) := mul_le_mul_right (hM _ (Set.mem_range_self i)) c
    _ = ε := by rw [mul_comm,ENNReal.div_mul_cancel hc hc']

theorem wfWeak_interpolated_tight (σ : ℝ) (i : ∀ N : ℕ, Fin (N+1)) :
    IsTightMeasureSet (range fun N => (chainPathLaw (wfSelectedChain N (σ/N))
      (fun j => ((j:ℕ):ℝ)/N) (N:ℝ) (i N) : Measure C(ℝ≥0,ℝ))) := by
  let ν N := (chainPathLaw (wfChain N) (fun j => ((j:ℕ):ℝ)/N) (N:ℝ) (i N) : Measure C(ℝ≥0,ℝ))
  apply tight_of_uniform_measure_domination _ ν (c := ENNReal.ofReal (Real.exp |σ|))
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top
  · intro N
    exact wfWeak_pathLaw_map_le N σ (i N) _ (measurable_rescaledPath (fun j : Fin (N+1) => ((j:ℕ):ℝ)/N) (N:ℝ))
  · have ht := wfChain_interpolatedPathLaw_tight i
    have he : (range ν) = (fun μ : ProbabilityMeasure C(ℝ≥0,ℝ) => (μ : Measure _)) ''
        (range fun N => chainPathLaw (wfChain N) (fun j => ((j:ℕ):ℝ)/N) (N:ℝ) (i N)) := by
      ext μ
      constructor
      · rintro ⟨N,rfl⟩
        exact ⟨_,⟨N,rfl⟩,rfl⟩
      · rintro ⟨_,⟨N,rfl⟩,rfl⟩
        exact ⟨N,rfl⟩
    rwa [he]

theorem wfWeak_raw_compactJ1_tight (σ : ℝ) {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T ℝ)]
    [BorelSpace (D T ℝ)] (i : ∀ N : ℕ, Fin (N+1)) :
    IsTightMeasureSet (range fun N => ((wfSelectedChain N (σ/N)).pathLaw (i N)).map (wfGrid hT N)) := by
  apply tight_of_uniform_measure_domination _ (fun N => ((wfChain N).pathLaw (i N)).map (wfGrid hT N))
    (c := ENNReal.ofReal (Real.exp |σ|)) (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top
    _ (wfChain_compactJ1_rawPathLaw_tight hT i)
  intro N
  apply wfWeak_pathLaw_map_le
  exact (measurable_integerGridPath _ hT).comp (Measurable.of_eval fun k =>
    (Measurable.of_discrete (f := fun j : Fin (N+1) => ((j:ℕ):ℝ)/N)).comp (measurable_pi_apply k))

end Rhone.Diffusion
