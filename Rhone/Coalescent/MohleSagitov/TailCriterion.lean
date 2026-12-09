/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.OffspringInterior
public import Rhone.Coalescent.MohleSagitov.TailDeterminesMeasure

/-! # The Möhle--Sagitov mass and upper-tail convergence criterion -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov

open MeasureTheory Finset Filter Topology Rhone.MarkovChain
open scoped ENNReal

private theorem positiveOrthant_compl_singleton :
    ∃ y : FiniteCoalescentSimplex 1, (offspringUpperOrthant (fun _ => 0))ᶜ = {y} := by
  let z : FiniteCoalescentSimplex 1 := ⟨fun _ => ⟨0, by norm_num⟩, by simp⟩
  refine ⟨z, ?_⟩
  ext y
  constructor
  · intro hy
    apply Set.mem_singleton_iff.mpr
    have hz : simplexCoordinate (0 : Fin 1) y = 0 := by
      apply le_antisymm _ (y.val 0).property.1
      by_contra! h
      exact hy (fun i => (Subsingleton.elim i 0) ▸ h)
    apply Subtype.ext
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst i
    exact Subtype.ext hz
  · rintro hy
    have hz : y = z := Set.mem_singleton_iff.mp hy
    subst y
    exact fun h => (lt_irrefl (0 : ℝ)) (h 0)

private theorem finiteSimplex_measure_eq_of_positiveOrthant_and_mass {r : ℕ} (hr : 0 < r)
    (μ ν : Measure (FiniteCoalescentSimplex r)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : μ Set.univ = ν Set.univ)
    (h : μ.restrict (offspringUpperOrthant (fun _ => 0)) =
      ν.restrict (offspringUpperOrthant (fun _ => 0)))
    (hface : 2 ≤ r → μ (offspringUpperOrthant (fun _ => 0))ᶜ = 0) :
    μ = ν := by
  let A := offspringUpperOrthant (fun _ : Fin r => 0)
  have hAm : MeasurableSet A := (isOpen_offspringUpperOrthant _).measurableSet
  have heA : μ A = ν A := by
    have ht := congrArg (fun ρ : Measure (FiniteCoalescentSimplex r) => ρ Set.univ) h
    simpa only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] using ht
  have hcompl : μ Aᶜ = ν Aᶜ := by
    rw [measure_compl hAm (measure_ne_top μ A), measure_compl hAm (measure_ne_top ν A), hm, heA]
  have hce : μ.restrict Aᶜ = ν.restrict Aᶜ := by
    by_cases hr' : 2 ≤ r
    · rw [Measure.restrict_eq_zero.mpr (hface hr'),
        Measure.restrict_eq_zero.mpr (hcompl.symm.trans (hface hr'))]
    · have hr1 : r = 1 := by omega
      subst r
      obtain ⟨z, hz⟩ := positiveOrthant_compl_singleton
      have hA' : Aᶜ = {z} := hz
      rw [hA', Measure.restrict_singleton, Measure.restrict_singleton, ← hA', hcompl]
  calc
    μ = μ.restrict A + μ.restrict Aᶜ := (Measure.restrict_add_restrict_compl hAm).symm
    _ = ν.restrict A + ν.restrict Aᶜ := by rw [h, hce]
    _ = ν := Measure.restrict_add_restrict_compl hAm

/-- Source: mohle_sagitov2001, eq. (16), (19), (21), (22), pp. 1550–1552, 1557–1558. -/
theorem centralMomentRepresentation_iff_pairVector_and_offspringTailLimits
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    {r : ℕ} (hr : 0 < r) (hc : ∀ᶠ N in atTop, 0 < (M N).pairCoalProb)
    (F : FiniteMeasure (FiniteCoalescentSimplex r)) :
    CentralMomentRepresentation M r (fun N => (M N).pairCoalProb) F ↔
    Tendsto (fun N => (M N).canonicalFactorialMoment (fun _ : Fin r => 2) /
      ((M N).pairCoalProb * (N : ℝ) ^ r)) atTop (𝓝 (F.mass : ℝ)) ∧
    ∀ x : Fin r → ℝ, (∀ i, 0 < x i) →
      (F : Measure (FiniteCoalescentSimplex r)) (frontier (offspringUpperOrthant x)) = 0 →
      Tendsto (fun N : ℕ =>
        (N : ℝ) ^ r / (M N).pairCoalProb * offspringTailProbabilitySequence M x N)
        atTop (𝓝 (∫ y in offspringUpperOrthant x, (∏ i, simplexCoordinate i y ^ 2)⁻¹
          ∂(F : Measure (FiniteCoalescentSimplex r)))) := by
  constructor
  · intro hF
    exact ⟨hF.mass_tendsto,
      tendsto_scaled_offspringTailProbabilitySequence_of_representation M _ hc F hF⟩
  · rintro ⟨hMass, hTail⟩
    apply representation_of_tendsto_offspringSimplexMeasureSequence M r _ hc
    let W := offspringSimplexMeasureSequence M r (fun N => (M N).pairCoalProb)
    have hmass := offspringSimplexMeasureSequence_mass_tendsto M r _ hc hMass
    obtain ⟨C, hC⟩ := offspringSimplexMeasureSequence_mass_bounded M r _ hmass
    apply (isCompact_setOfPred_finiteMeasure_le_of_compactSpace
      (FiniteCoalescentSimplex r) C).tendsto_nhds_of_unique_mapClusterPt hC
    intro μ _ hμ
    let l : Filter ℕ := atTop ⊓ comap W (𝓝 μ)
    have hne : NeBot l := neBot_inf_comap_iff_map.mpr (by
      simpa only [MapClusterPt, ClusterPt, inf_comm] using hμ)
    have hl : l ≤ atTop := inf_le_left
    have hW : Tendsto W l (𝓝 μ) := tendsto_iff_comap.mpr inf_le_right
    have hmμ : μ.mass = F.mass := by
      apply NNReal.coe_injective
      have h := NNReal.continuous_coe.continuousAt.tendsto.comp hW.mass
      exact tendsto_nhds_unique h (hmass.mono_left hl)
    have heMass : (μ : Measure (FiniteCoalescentSimplex r)) Set.univ =
        (F : Measure (FiniteCoalescentSimplex r)) Set.univ := by
      rw [← FiniteMeasure.ennreal_mass, ← FiniteMeasure.ennreal_mass, hmμ]
    have ht := restrict_positiveOffspringOrthant_eq_of_continuity_inverseSquareTails
      (μ : Measure (FiniteCoalescentSimplex r)) (F : Measure (FiniteCoalescentSimplex r))
    have heOrthant : (μ : Measure (FiniteCoalescentSimplex r)).restrict
          (offspringUpperOrthant (fun _ => 0)) =
        (F : Measure (FiniteCoalescentSimplex r)).restrict
          (offspringUpperOrthant (fun _ => 0)) := by
      apply ht
      intro x hx hμnull hFnull
      have hn (ρ : Measure (FiniteCoalescentSimplex r))
          (h : ∀ i, ρ {y | simplexCoordinate i y = x i} = 0) :
          ρ (frontier (offspringUpperOrthant x)) = 0 :=
        measure_mono_null (frontier_offspringUpperOrthant_subset x) (measure_iUnion_null h)
      have hμlim := tendsto_scaled_offspringTailProbabilitySequence_of_weak_limit
        M _ hc μ hl hW x hx (hn μ hμnull)
      exact tendsto_nhds_unique hμlim ((hTail x hx (hn F hFnull)).mono_left hl)
    apply FiniteMeasure.toMeasure_injective
    exact finiteSimplex_measure_eq_of_positiveOrthant_and_mass hr _ _ heMass heOrthant
      (fun h => offspringSimplexMeasureSequence_cluster_posOrthant_compl_null M h hc μ hμ)

end Rhone.Coalescent.MohleSagitov
