/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.ZeroMutationFixation

/-! # Decomposition into stationary fixed-allele laws -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory Diffusion Set Filter Finset Function
open scoped NNReal ENNReal

variable {KA KB : ℕ} {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable {i₀ : Fin KA} {σ : ℝ} {π : Measure (gameteSimplex KA KB)}
variable {Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}

private theorem invariant_restrict_of_invariant_partition
    {α ι : Type*} [MeasurableSpace α] (F : ι → Set α) (hF : ∀ i, MeasurableSet (F i))
    (hdisj : Pairwise (Disjoint on F)) (K : Kernel α α) (μ : Measure α)
    (hμ : K ∘ₘ μ = μ) (hcover : ∀ᵐ x ∂μ, ∃ i, x ∈ F i)
    (hK : ∀ i x, x ∈ F i → ∀ᵐ y ∂K x, y ∈ F i) (i : ι) :
    K ∘ₘ (μ.restrict (F i)) = μ.restrict (F i) := by
  ext E hE
  rw [Measure.bind_apply hE K.aemeasurable, Measure.restrict_apply hE, ← hμ,
    Measure.bind_apply (hE.inter (hF i)) K.aemeasurable, ← lintegral_indicator (hF i), hμ]
  apply lintegral_congr_ae
  filter_upwards [hcover] with x hx
  by_cases hxi : x ∈ F i
  · rw [indicator_of_mem hxi, ← Measure.restrict_apply hE,
      Measure.restrict_eq_self_of_ae_mem (hK i x hxi)]
  · rw [indicator_of_notMem hxi]
    obtain ⟨j, hj⟩ := hx
    have hij : i ≠ j := fun h => hxi (h ▸ hj)
    have hsub : E ∩ F i ⊆ (F j)ᶜ :=
      inter_subset_right.trans (Set.disjoint_left.1 (hdisj hij))
    exact (measure_mono_null hsub (ae_iff.mp (hK j x hj))).symm

private theorem eq_sum_restrict_of_partition
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] (F : ι → Set α)
    (hF : ∀ i, MeasurableSet (F i)) (hdisj : Pairwise (Disjoint on F))
    (μ : Measure α) (hcover : ∀ᵐ x ∂μ, ∃ i, x ∈ F i) :
    μ = ∑ i, μ.restrict (F i) := by
  have hU : ∀ᵐ x ∂μ, x ∈ ⋃ i, F i := hcover.mono fun _ hx => mem_iUnion.2 hx
  have hμ := Measure.restrict_eq_self_of_ae_mem hU
  ext E hE
  calc
    μ E = (μ.restrict (⋃ i, F i)) E := congrArg (fun m : Measure α => m E) hμ.symm
    _ = μ (⋃ i, E ∩ F i) := by rw [Measure.restrict_apply hE, inter_iUnion]
    _ = (∑ i, μ.restrict (F i)) E := by
      rw [measure_iUnion (fun _ _ hij => (hdisj hij).mono inter_subset_right inter_subset_right)
        (fun i => hE.inter (hF i)), tsum_fintype, Measure.finsetSum_apply _ _ E]
      simp only [Measure.restrict_apply hE]

private theorem processStationary_of_invariant_family
    {κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)} [IsMarkovKernel κ]
    (hκ : ∀ x, IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ (Measure.dirac x) (κ x))
    (μ : Measure (gameteSimplex KA KB)) [IsProbabilityMeasure μ]
    (hinv : ∀ t : ℝ≥0, twoLocusTransition κ t ∘ₘ μ = μ) :
    IsProcessStationary θA θB ρ πA πB i₀ σ μ (κ ∘ₘ μ) := by
  have hP := IsTwoLocusProcessLaw.of_pathKernel (ν := μ) κ hκ
  refine ⟨hP, ?_⟩
  have hemb : MeasurableEmbedding (Subtype.val : gameteSimplex KA KB → Fin KA × Fin KB → ℝ) :=
    MeasurableEmbedding.subtype_coe isCompact_gameteSimplex.isClosed.measurableSet
  have h0 : twoLocusMarginal (κ ∘ₘ μ) 0 = μ := by
    rw [twoLocusMarginal, hP.initial, hemb.comap_map]
  intro t
  have hm := hP.marginal_transition κ hκ 0 t
  rw [h0, zero_add, hinv t] at hm
  have hmap := congrArg (fun m : Measure (gameteSimplex KA KB) => m.map Subtype.val) hm
  rw [twoLocusMarginal, hemb.map_comap, Subtype.range_coe,
    Measure.restrict_eq_self_of_ae_mem] at hmap
  · exact hmap.symm
  · exact (ae_map_iff (ContinuousMap.measurable_eval t).aemeasurable
      isCompact_gameteSimplex.isClosed.measurableSet).2 (hP.mem.mono fun w hw => hw t)

private theorem stationary_mixture_of_invariant_partition
    {ι : Type*} [Fintype ι] (F : ι → Set (gameteSimplex KA KB))
    (hF : ∀ i, MeasurableSet (F i)) (hdisj : Pairwise (Disjoint on F))
    (hQ : IsProcessStationary θA θB ρ πA πB i₀ σ π Q) (hcover : ∀ᵐ x ∂π, ∃ i, x ∈ F i)
    {κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)} [IsMarkovKernel κ]
    (hκ : ∀ x, IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ (Measure.dirac x) (κ x))
    (hK : ∀ (t : ℝ≥0) i x, x ∈ F i → ∀ᵐ y ∂twoLocusTransition κ t x, y ∈ F i)
    (h0 : ∀ i, ∃ (μ : Measure (gameteSimplex KA KB)) (P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)),
      IsProcessStationary θA θB ρ πA πB i₀ σ μ P ∧ ∀ᵐ x ∂μ, x ∈ F i) :
    ∃ (μ : ι → Measure (gameteSimplex KA KB)) (P : ι → Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)),
      (∀ i, IsProcessStationary θA θB ρ πA πB i₀ σ (μ i) (P i) ∧ ∀ᵐ x ∂μ i, x ∈ F i) ∧
      π = ∑ i, π (F i) • μ i := by
  classical
  let : IsProbabilityMeasure π := hQ.isStationaryLaw.1
  have heach (i : ι) : ∃ (μ : Measure (gameteSimplex KA KB))
      (P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)),
      (IsProcessStationary θA θB ρ πA πB i₀ σ μ P ∧ ∀ᵐ x ∂μ, x ∈ F i) ∧
      π.restrict (F i) = π (F i) • μ := by
    by_cases hi : π (F i) = 0
    · obtain ⟨μ, P, hP, hμ⟩ := h0 i
      exact ⟨μ, P, ⟨hP, hμ⟩, by rw [Measure.restrict_eq_zero.2 hi, hi, zero_smul]⟩
    · let μ : Measure (gameteSimplex KA KB) := (π (F i))⁻¹ • π.restrict (F i)
      have hfin := measure_ne_top π (F i)
      let : IsProbabilityMeasure μ := ⟨by
        rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
          univ_inter, ENNReal.inv_mul_cancel hi hfin]⟩
      have hinv (t : ℝ≥0) : twoLocusTransition κ t ∘ₘ μ = μ := by
        rw [Measure.comp_smul, invariant_restrict_of_invariant_partition F hF hdisj
          (twoLocusTransition κ t) π (hQ.invariant_twoLocusTransition κ hκ t) hcover (hK t) i]
      refine ⟨μ, κ ∘ₘ μ, ⟨processStationary_of_invariant_family hκ μ hinv,
        Measure.ae_smul_measure (ae_restrict_mem (hF i)) _⟩, ?_⟩
      rw [show μ = (π (F i))⁻¹ • π.restrict (F i) from rfl,
        smul_smul, ENNReal.mul_inv_cancel hi hfin, one_smul]
  choose μ P hμ hweights using heach
  exact ⟨μ, P, hμ, (eq_sum_restrict_of_partition F hF hdisj π hcover).trans (sum_congr rfl
    fun i _ => hweights i)⟩

theorem IsProcessStationary.exists_fixedAFace_mixture_of_zero_mutation
    (hQ : IsProcessStationary 0 θB ρ πA πB i₀ σ π Q)
    (hθB : 0 < θB) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    ∃ (μ : Fin KA → Measure (gameteSimplex KA KB))
      (P : Fin KA → Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)),
      (∀ a, IsProcessStationary 0 θB ρ πA πB i₀ σ (μ a) (P a) ∧
        ∀ᵐ x ∂μ a, x ∈ twoLocusFixedAFace a) ∧
      π = ∑ a, π (twoLocusFixedAFace a) • μ a := by
  obtain ⟨κ, hMarkov, hκ⟩ := twoLocus_processPathKernel_exists le_rfl hθB.le hρ
    hπA0 hπB0 hπA hπB i₀ σ
  let : IsMarkovKernel κ := hMarkov
  refine stationary_mixture_of_invariant_partition twoLocusFixedAFace
    (fun i => (isClosed_twoLocusFixedAFace i).measurableSet)
    (fun _ _ => disjoint_twoLocusFixedAFace)
    hQ (stationaryLaw_fixedAFace_ae_of_zero_mutation hQ.isStationaryLaw hπB) hκ ?_ ?_
  · intro t i x hx
    exact (hκ x).marginal_fixedAFace_ae_of_zero_mutation hπB i
      ((ae_dirac_iff (isClosed_twoLocusFixedAFace i).measurableSet).2 hx) t
  · exact exists_isProcessStationary_on_fixedAFace_of_zero_mutation hθB hρ hπB0 hπB

theorem IsProcessStationary.exists_fixedBFace_mixture_of_zero_mutation
    (hQ : IsProcessStationary θA 0 ρ πA πB i₀ σ π Q)
    (hθA : 0 < θA) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    ∃ (μ : Fin KB → Measure (gameteSimplex KA KB))
      (P : Fin KB → Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)),
      (∀ b, IsProcessStationary θA 0 ρ πA πB i₀ σ (μ b) (P b) ∧
        ∀ᵐ x ∂μ b, x ∈ twoLocusFixedBFace b) ∧
      π = ∑ b, π (twoLocusFixedBFace b) • μ b := by
  obtain ⟨κ, hMarkov, hκ⟩ := twoLocus_processPathKernel_exists hθA.le le_rfl hρ
    hπA0 hπB0 hπA hπB i₀ σ
  let : IsMarkovKernel κ := hMarkov
  refine stationary_mixture_of_invariant_partition twoLocusFixedBFace
    (fun i => (isClosed_twoLocusFixedBFace i).measurableSet)
    (fun _ _ => disjoint_twoLocusFixedBFace)
    hQ (stationaryLaw_fixedBFace_ae_of_zero_mutation hQ.isStationaryLaw hπA) hκ ?_ ?_
  · intro t i x hx
    exact (hκ x).marginal_fixedBFace_ae_of_zero_mutation hπA i
      ((ae_dirac_iff (isClosed_twoLocusFixedBFace i).measurableSet).2 hx) t
  · exact exists_isProcessStationary_on_fixedBFace_of_zero_mutation hθA hρ hπA0 hπA

theorem exists_isProcessStationary_weighted_sum
    {ι : Type*} [Fintype ι] (w : ι → ℝ≥0∞) (hw : ∑ i, w i = 1)
    (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    (μ : ι → Measure (gameteSimplex KA KB)) (P : ι → Measure C(ℝ≥0, Fin KA × Fin KB → ℝ))
    (hP : ∀ i, IsProcessStationary θA θB ρ πA πB i₀ σ (μ i) (P i)) :
    ∃ R : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ),
      IsProcessStationary θA θB ρ πA πB i₀ σ (∑ i, w i • μ i) R := by
  classical
  obtain ⟨κ, hMarkov, hκ⟩ := twoLocus_processPathKernel_exists hθA hθB hρ
    hπA0 hπB0 hπA hπB i₀ σ
  let : IsMarkovKernel κ := hMarkov
  let ν : Measure (gameteSimplex KA KB) := ∑ i, w i • μ i
  have huniv (i : ι) : μ i univ = 1 := (hP i).isStationaryLaw.1.measure_univ
  let : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.finsetSum_apply, Measure.smul_apply, huniv, smul_eq_mul, mul_one]
    exact hw⟩
  have hinv (t : ℝ≥0) (s : Finset ι) :
      twoLocusTransition κ t ∘ₘ (∑ i ∈ s, w i • μ i) = ∑ i ∈ s, w i • μ i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi hrec =>
      simp only [Finset.sum_insert hi, Measure.comp_add, Measure.comp_smul,
        (hP i).invariant_twoLocusTransition κ hκ t, hrec]
  exact ⟨κ ∘ₘ ν, processStationary_of_invariant_family hκ ν (fun t => hinv t univ)⟩

end Rhone.Coalescent
