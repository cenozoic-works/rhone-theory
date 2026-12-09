/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.ZeroMutationFaces

/-! # Stationary uniqueness and geometric convergence within fixed-allele faces -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory InformationTheory Diffusion Set Filter Topology
open scoped NNReal ENNReal

variable {KA KB : ℕ} {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable {i₀ : Fin KA} {σ : ℝ} {ν π : Measure (gameteSimplex KA KB)}
variable {P Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}

private theorem IsTwoLocusProcessLaw.path_mem_of_marginal_mem_closed
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (F : Set (gameteSimplex KA KB)) (hF : IsClosed F)
    (hm : ∀ t : ℝ≥0, ∀ᵐ x ∂twoLocusMarginal P t, x ∈ F) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ Subtype.val '' F := by
  let B : Set (Fin KA × Fin KB → ℝ) := Subtype.val '' F
  have hB : IsClosed B := (hF.isCompact.image continuous_subtype_val).isClosed
  have hEmb : MeasurableEmbedding (Subtype.val : gameteSimplex KA KB → Fin KA × Fin KB → ℝ) :=
    MeasurableEmbedding.subtype_coe isCompact_gameteSimplex.isClosed.measurableSet
  have ht (t : ℝ≥0) : ∀ᵐ w ∂P, w t ∈ B := by
    have he : (twoLocusMarginal P t).map Subtype.val = P.map (fun w => w t) := by
      rw [twoLocusMarginal, hEmb.map_comap, Subtype.range_coe]
      exact Measure.restrict_eq_self_of_ae_mem ((ae_map_iff
        (ContinuousMap.measurable_eval t).aemeasurable
        isCompact_gameteSimplex.isClosed.measurableSet).2 (hP.mem.mono fun w hw => hw t))
    apply (ae_map_iff (ContinuousMap.measurable_eval t).aemeasurable hB.measurableSet).1
    rw [← he]
    exact (ae_map_iff measurable_subtype_coe.aemeasurable hB.measurableSet).2
      ((hm t).mono fun y hy => mem_image_of_mem Subtype.val hy)
  let d := TopologicalSpace.denseSeq (ℝ≥0)
  have hdense := TopologicalSpace.denseRange_denseSeq (ℝ≥0)
  filter_upwards [ae_all_iff.2 (fun n => ht (d n))] with w hw t
  have hsub : range d ⊆ w ⁻¹' B := range_subset_iff.mpr hw
  have hsup := closure_minimal hsub (hB.preimage w.continuous)
  rw [hdense.closure_eq] at hsup
  exact hsup (mem_univ t)

private theorem targeted_parent_nonneg {K : ℕ} (a i : Fin K) :
    0 ≤ (if i = a then (1 : ℝ) else 0) := by
  split_ifs <;> norm_num

private theorem targeted_parent_sum {K : ℕ} (a : Fin K) :
    (∑ i : Fin K, if i = a then (1 : ℝ) else 0) = 1 := by simp

theorem IsProcessStationary.fixedAFace_geometric_marginals
    (hQ : IsProcessStationary 0 θB ρ πA πB i₀ σ π Q)
    (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ ν P)
    (hθB : 0 < θB) (hρ : 0 ≤ ρ) (hπB0 : ∀ j, 0 ≤ πB j) (hπB : ∑ j, πB j = 1)
    (a : Fin KA) (hπF : ∀ᵐ x ∂π, x ∈ twoLocusFixedAFace a)
    (hνF : ∀ᵐ x ∂ν, x ∈ twoLocusFixedAFace a) :
    let τ := twoLocusSelectedMinorizationLag 1 θB σ
    (∀ n : ℕ, ∀ t : ℝ≥0, n • τ ≤ t → ∀ E : Set (gameteSimplex KA KB),
      |(twoLocusMarginal P t).real E - π.real E| ≤ (1 / 2 : ℝ) ^ n) ∧
    (∀ s : ℝ≥0, ∀ n : ℕ,
      klDiv (twoLocusMarginal P (s + n • τ)) π ≤
        (1 / 2 : ℝ≥0∞) ^ n * klDiv (twoLocusMarginal P s) π) := by
  let p : Fin KA → ℝ := fun i => if i = a then 1 else 0
  have hPathP := hP.path_mem_of_marginal_mem_closed _ (isClosed_twoLocusFixedAFace a)
    (hP.marginal_fixedAFace_ae_of_zero_mutation hπB a hνF)
  have hPathQ := hQ.1.path_mem_of_marginal_mem_closed _ (isClosed_twoLocusFixedAFace a)
    (hQ.1.marginal_fixedAFace_ae_of_zero_mutation hπB a hπF)
  have hP' := hP.with_targeted_locusA_mutation_on_fixedFace a hPathP
  have hQ' : IsProcessStationary 1 θB ρ p πB i₀ σ π Q :=
    ⟨hQ.1.with_targeted_locusA_mutation_on_fixedFace a hPathQ, hQ.2⟩
  obtain ⟨κ, hMarkov, hκ⟩ := twoLocus_processPathKernel_exists
    zero_le_one hθB.le hρ (targeted_parent_nonneg a) hπB0 (targeted_parent_sum a) hπB i₀ σ
  let : IsMarkovKernel κ := hMarkov
  have h := hQ'.geometric_marginal_convergence_at_lag zero_lt_one hθB hρ
    (targeted_parent_nonneg a) hπB0 (targeted_parent_sum a) hπB hP' κ hκ
  exact ⟨h.1, h.2.1⟩

theorem IsProcessStationary.fixedBFace_geometric_marginals
    (hQ : IsProcessStationary θA 0 ρ πA πB i₀ σ π Q)
    (hP : IsTwoLocusProcessLaw θA 0 ρ πA πB i₀ σ ν P)
    (hθA : 0 < θA) (hρ : 0 ≤ ρ) (hπA0 : ∀ i, 0 ≤ πA i) (hπA : ∑ i, πA i = 1)
    (b : Fin KB) (hπF : ∀ᵐ x ∂π, x ∈ twoLocusFixedBFace b)
    (hνF : ∀ᵐ x ∂ν, x ∈ twoLocusFixedBFace b) :
    let τ := twoLocusSelectedMinorizationLag θA 1 σ
    (∀ n : ℕ, ∀ t : ℝ≥0, n • τ ≤ t → ∀ E : Set (gameteSimplex KA KB),
      |(twoLocusMarginal P t).real E - π.real E| ≤ (1 / 2 : ℝ) ^ n) ∧
    (∀ s : ℝ≥0, ∀ n : ℕ,
      klDiv (twoLocusMarginal P (s + n • τ)) π ≤
        (1 / 2 : ℝ≥0∞) ^ n * klDiv (twoLocusMarginal P s) π) := by
  let p : Fin KB → ℝ := fun j => if j = b then 1 else 0
  have hPathP := hP.path_mem_of_marginal_mem_closed _ (isClosed_twoLocusFixedBFace b)
    (hP.marginal_fixedBFace_ae_of_zero_mutation hπA b hνF)
  have hPathQ := hQ.1.path_mem_of_marginal_mem_closed _ (isClosed_twoLocusFixedBFace b)
    (hQ.1.marginal_fixedBFace_ae_of_zero_mutation hπA b hπF)
  have hP' := hP.with_targeted_locusB_mutation_on_fixedFace b hPathP
  have hQ' : IsProcessStationary θA 1 ρ πA p i₀ σ π Q :=
    ⟨hQ.1.with_targeted_locusB_mutation_on_fixedFace b hPathQ, hQ.2⟩
  obtain ⟨κ, hMarkov, hκ⟩ := twoLocus_processPathKernel_exists
    hθA.le zero_le_one hρ hπA0 (targeted_parent_nonneg b) hπA (targeted_parent_sum b) i₀ σ
  let : IsMarkovKernel κ := hMarkov
  have h := hQ'.geometric_marginal_convergence_at_lag hθA zero_lt_one hρ
    hπA0 (targeted_parent_nonneg b) hπA (targeted_parent_sum b) hP' κ hκ
  exact ⟨h.1, h.2.1⟩

private theorem eq_of_geometrically_close_events
    [IsFiniteMeasure π] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, ∀ E : Set (gameteSimplex KA KB), |ν.real E - π.real E| ≤ (1 / 2 : ℝ) ^ n) :
    ν = π := by
  ext E _
  have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hle : |ν.real E - π.real E| ≤ 0 := ge_of_tendsto ht (Eventually.of_forall fun n => h n E)
  have he := abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    (sub_eq_zero.mp he)

theorem IsProcessStationary.unique_on_fixedAFace_of_zero_mutation
    (hQ : IsProcessStationary 0 θB ρ πA πB i₀ σ π Q)
    (hP : IsProcessStationary 0 θB ρ πA πB i₀ σ ν P)
    (hθB : 0 < θB) (hρ : 0 ≤ ρ) (hπB0 : ∀ j, 0 ≤ πB j) (hπB : ∑ j, πB j = 1)
    (a : Fin KA) (hπF : ∀ᵐ x ∂π, x ∈ twoLocusFixedAFace a)
    (hνF : ∀ᵐ x ∂ν, x ∈ twoLocusFixedAFace a) : ν = π := by
  let : IsProbabilityMeasure π := hQ.isStationaryLaw.1
  let : IsProbabilityMeasure ν := hP.isStationaryLaw.1
  have h := (hQ.fixedAFace_geometric_marginals hP.1 hθB hρ hπB0 hπB a hπF hνF).1
  apply eq_of_geometrically_close_events
  intro n E
  simpa only [hP.marginal_eq] using
    h n (n • twoLocusSelectedMinorizationLag 1 θB σ) le_rfl E

theorem IsProcessStationary.unique_on_fixedBFace_of_zero_mutation
    (hQ : IsProcessStationary θA 0 ρ πA πB i₀ σ π Q)
    (hP : IsProcessStationary θA 0 ρ πA πB i₀ σ ν P)
    (hθA : 0 < θA) (hρ : 0 ≤ ρ) (hπA0 : ∀ i, 0 ≤ πA i) (hπA : ∑ i, πA i = 1)
    (b : Fin KB) (hπF : ∀ᵐ x ∂π, x ∈ twoLocusFixedBFace b)
    (hνF : ∀ᵐ x ∂ν, x ∈ twoLocusFixedBFace b) : ν = π := by
  let : IsProbabilityMeasure π := hQ.isStationaryLaw.1
  let : IsProbabilityMeasure ν := hP.isStationaryLaw.1
  have h := (hQ.fixedBFace_geometric_marginals hP.1 hθA hρ hπA0 hπA b hπF hνF).1
  apply eq_of_geometrically_close_events
  intro n E
  simpa only [hP.marginal_eq] using
    h n (n • twoLocusSelectedMinorizationLag θA 1 σ) le_rfl E

theorem existsUnique_isProcessStationary_on_fixedAFace_of_zero_mutation
    (hθB : 0 < θB) (hρ : 0 ≤ ρ) (hπB0 : ∀ j, 0 ≤ πB j) (hπB : ∑ j, πB j = 1)
    (a : Fin KA) :
    ∃! μ : Measure (gameteSimplex KA KB),
      (∃ Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ),
        IsProcessStationary 0 θB ρ πA πB i₀ σ μ Q) ∧ ∀ᵐ x ∂μ, x ∈ twoLocusFixedAFace a := by
  obtain ⟨π, Q, hQ, hπ⟩ := exists_isProcessStationary_on_fixedAFace_of_zero_mutation
    hθB hρ hπB0 hπB a
  refine ⟨π, ⟨⟨Q, hQ⟩, hπ⟩, ?_⟩
  rintro μ ⟨⟨P, hP⟩, hμ⟩
  exact hQ.unique_on_fixedAFace_of_zero_mutation hP hθB hρ hπB0 hπB a hπ hμ

theorem existsUnique_isProcessStationary_on_fixedBFace_of_zero_mutation
    (hθA : 0 < θA) (hρ : 0 ≤ ρ) (hπA0 : ∀ i, 0 ≤ πA i) (hπA : ∑ i, πA i = 1)
    (b : Fin KB) :
    ∃! μ : Measure (gameteSimplex KA KB),
      (∃ Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ),
        IsProcessStationary θA 0 ρ πA πB i₀ σ μ Q) ∧ ∀ᵐ x ∂μ, x ∈ twoLocusFixedBFace b := by
  obtain ⟨π, Q, hQ, hπ⟩ := exists_isProcessStationary_on_fixedBFace_of_zero_mutation
    hθA hρ hπA0 hπA b
  refine ⟨π, ⟨⟨Q, hQ⟩, hπ⟩, ?_⟩
  rintro μ ⟨⟨P, hP⟩, hμ⟩
  exact hQ.unique_on_fixedBFace_of_zero_mutation hP hθA hρ hπA0 hπA b hπ hμ

private theorem recombination_score_eq_zero_on_fixedAFace
    {x : gameteSimplex KA KB} {a : Fin KA} (hx : x ∈ twoLocusFixedAFace a)
    (g : Fin KA × Fin KB) :
    MvPolynomial.eval x.val (margA g.1) * MvPolynomial.eval x.val (margB g.2) - x.val g = 0 := by
  classical
  have hOthers (i : Fin KA) (hi : i ≠ a) : MvPolynomial.eval x.val (margA i) = 0 := by
    simp [margA, show ∀ j, x.val (i, j) = 0 from hx i hi]
  have hA : MvPolynomial.eval x.val (margA a) = 1 := by
    have hsum := sum_eval_margA x.property.2
    rwa [Finset.sum_eq_single a (fun i _ hi => hOthers i hi)
      (fun h => (h (Finset.mem_univ a)).elim)] at hsum
  have hB (j : Fin KB) : MvPolynomial.eval x.val (margB j) = x.val (a, j) := by
    simp only [margB, map_sum, MvPolynomial.eval_X]
    exact Finset.sum_eq_single a (fun i _ hi => hx i hi j)
      (fun h => (h (Finset.mem_univ a)).elim)
  obtain ⟨i, j⟩ := g
  by_cases hi : i = a
  · subst i
    simp only [hA, hB, one_mul, sub_self]
  · simp only [hOthers i hi, zero_mul, hx i hi j, sub_zero]

private theorem recombination_score_eq_zero_on_fixedBFace
    {x : gameteSimplex KA KB} {b : Fin KB} (hx : x ∈ twoLocusFixedBFace b)
    (g : Fin KA × Fin KB) :
    MvPolynomial.eval x.val (margA g.1) * MvPolynomial.eval x.val (margB g.2) - x.val g = 0 := by
  classical
  have hOthers (j : Fin KB) (hj : j ≠ b) : MvPolynomial.eval x.val (margB j) = 0 := by
    simp [margB, show ∀ i, x.val (i, j) = 0 from hx j hj]
  have hB : MvPolynomial.eval x.val (margB b) = 1 := by
    have hsum := sum_eval_margB x.property.2
    rwa [Finset.sum_eq_single b (fun j _ hj => hOthers j hj)
      (fun h => (h (Finset.mem_univ b)).elim)] at hsum
  have hA (i : Fin KA) : MvPolynomial.eval x.val (margA i) = x.val (i, b) := by
    simp only [margA, map_sum, MvPolynomial.eval_X]
    exact Finset.sum_eq_single b (fun j _ hj => hx j hj i)
      (fun h => (h (Finset.mem_univ b)).elim)
  obtain ⟨i, j⟩ := g
  by_cases hj : j = b
  · subst j
    simp only [hA, hB, mul_one, sub_self]
  · simp only [hOthers j hj, mul_zero, hx j hj i, sub_zero]

private theorem eval_twoLocusGenerator_recombination_eq_of_zero_score
    {x : gameteSimplex KA KB} (ρ' : ℝ)
    (h : ∀ g : Fin KA × Fin KB,
      MvPolynomial.eval x.val (margA g.1) * MvPolynomial.eval x.val (margB g.2) - x.val g = 0)
    (f : MvPolynomial (Fin KA × Fin KB) ℝ) :
    MvPolynomial.eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ f) =
      MvPolynomial.eval x.val (twoLocusGenerator θA θB ρ' πA πB i₀ σ f) := by
  simp only [eval_twoLocusGenerator_eq_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  simp only [twoLocusDrift, neutralDrift, map_add, map_mul, map_sub, MvPolynomial.eval_C,
    MvPolynomial.eval_X, h, mul_zero, add_zero]

theorem eval_twoLocusGenerator_recombination_eq_on_fixedAFace
    {x : gameteSimplex KA KB} {a : Fin KA} (hx : x ∈ twoLocusFixedAFace a)
    (ρ' : ℝ) (f : MvPolynomial (Fin KA × Fin KB) ℝ) :
    MvPolynomial.eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ f) =
      MvPolynomial.eval x.val (twoLocusGenerator θA θB ρ' πA πB i₀ σ f) :=
  eval_twoLocusGenerator_recombination_eq_of_zero_score ρ'
    (recombination_score_eq_zero_on_fixedAFace hx) f

theorem eval_twoLocusGenerator_recombination_eq_on_fixedBFace
    {x : gameteSimplex KA KB} {b : Fin KB} (hx : x ∈ twoLocusFixedBFace b)
    (ρ' : ℝ) (f : MvPolynomial (Fin KA × Fin KB) ℝ) :
    MvPolynomial.eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ f) =
      MvPolynomial.eval x.val (twoLocusGenerator θA θB ρ' πA πB i₀ σ f) :=
  eval_twoLocusGenerator_recombination_eq_of_zero_score ρ'
    (recombination_score_eq_zero_on_fixedBFace hx) f

end Rhone.Coalescent
