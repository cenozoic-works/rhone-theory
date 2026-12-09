/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.ProcessEntropy
public import Rhone.Diffusion.TwoLocus.MoranGridLimit
public import Rhone.Probability.WeakConvergence.WeakLimitDomination

/-! # Minorization passes from the Moran grid to the two-locus diffusion -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory Rhone.Probability Diffusion Filter Set Topology
open scoped NNReal ENNReal

variable {KA KB : ℕ}

theorem twoLocusTransition_minorization_of_moran_grid
    {θA θB ρ : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (i₀ : Fin KA) (σ : ℝ)
    (κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ))
    (hκ : ∀ x, IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ (Measure.dirac x) (κ x))
    (t : ℝ≥0) (c : ℝ≥0) (ηs : ℕ → ProbabilityMeasure (gameteSimplex KA KB))
    (hGrid : ∀ᶠ n in atTop, ∀ v,
      (c : ℝ≥0∞) • (((ηs n).map Subtype.val) : Measure (Fin KA × Fin KB → ℝ)) ≤
        (moranGridTransition hθA hθB hρ hπA0 hπB0 hπA hπB i₀ σ t n v : Measure _)) :
    ∃ η : ProbabilityMeasure (gameteSimplex KA KB),
      ∀ x, (c : ℝ≥0∞) • (η : Measure (gameteSimplex KA KB)) ≤ twoLocusTransition κ t x := by
  let S := gameteSimplex KA KB
  let E := Fin KA × Fin KB → ℝ
  have hTight : IsTightMeasureSet {((μ : ProbabilityMeasure S) : Measure S) | μ ∈ range ηs} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    refine ⟨univ, isCompact_univ, ?_⟩
    intro μ _
    simp
  have hCompact := isCompact_closure_of_isTightMeasureSet hTight
  obtain ⟨η, _, φ, hφ, hη⟩ := hCompact.tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  have hφ' := hφ.tendsto_atTop
  have hη' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (ηs ∘ φ) η hη
    (continuous_subtype_val : Continuous (Subtype.val : S → E))
  obtain ⟨K, hK, z, hWeak⟩ := twoLocus_fixedStart_pathLaw_kernel_with_weak_approximation
    hθA hθB hρ hπA0 hπB0 hπA hπB i₀ σ
  refine ⟨η, fun x => ?_⟩
  have hLaw : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ (Measure.dirac x) (K x) := by
    obtain ⟨hProb, hStart, hMem, hM⟩ := hK x
    let : IsProbabilityMeasure (K x) := hProb
    refine ⟨hProb, ?_, hMem, hM⟩
    rw [Measure.map_congr hStart, Measure.map_const, Measure.map_dirac' measurable_subtype_coe,
      measure_univ, one_smul]
  have hEq := hLaw.unique (hκ x)
  have hGridConv := moranGridTransition_tendsto_of_path hθA hθB hρ
    hπA0 hπB0 hπA hπB i₀ σ (fun n => z n x) (hWeak x) t
  have hBound := smul_le_of_weak_limits hη' (hGridConv.comp hφ') c
    ((hφ'.eventually hGrid).mono fun j hj => hj (z (φ j) x))
  change (c : ℝ≥0∞) • ((η : Measure S).map Subtype.val) ≤
    (K x).map (fun w => w t) at hBound
  change (c : ℝ≥0∞) • (η : Measure S) ≤
    ((κ x).map (fun w => w t)).comap Subtype.val
  let e : MeasurableEmbedding (Subtype.val : S → E) :=
    MeasurableEmbedding.subtype_coe isCompact_gameteSimplex.isClosed.measurableSet
  apply Measure.le_iff.2
  intro B hB
  rw [Measure.smul_apply, smul_eq_mul, e.comap_apply]
  have h := hBound (Subtype.val '' B)
  rw [hEq, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply e.measurable (e.measurableSet_image' hB), e.injective.preimage_image] at h
  exact h

end Rhone.Coalescent
