/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.InfinitesimalPedigreeTraitLimit
/-! # Perfect linkage in the additive finite-pedigree model -/
@[expose] public section
open MeasureTheory ProbabilityTheory Rhone.Combinatorics Filter Topology
open scoped ENNReal

namespace Rhone.Statistics

variable {n : ℕ}

def founderPedigree (n : ℕ) : Pedigree n :=
  ⟨fun _ => none, by simp⟩

def linkedFounderCopy (P : Pedigree n) (c : Fin n → Bool) (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  z (geneFounder P c i)

theorem continuous_linkedFounderCopy (P : Pedigree n) (c : Fin n → Bool) :
    Continuous (linkedFounderCopy P c) :=
  continuous_pi fun i => continuous_apply (geneFounder P c i)

theorem measurable_linkedFounderCopy (P : Pedigree n) :
    Measurable (fun ω : (Fin n → ℝ) × (Fin n → Bool) => linkedFounderCopy P ω.2 ω.1) := by
  apply Measurable.of_eval
  intro i
  simpa [linkedFounderCopy] using inherited_effect_measurable 0 (fun c => geneFounder P c i)

noncomputable def perfectlyLinkedTrait (P : Pedigree n) (m : ℝ) (M : ℕ)
    (ω : (Fin M → (Fin n → ℝ) × (Fin n → Bool)) × (Fin n → Bool)) : Fin n → ℝ :=
  linkedFounderCopy P ω.2 (traitDeviation (founderPedigree n) m M ω.1)

noncomputable def perfectlyLinkedGaussian (P : Pedigree n) (v : NNReal) :
    Measure (Fin n → ℝ) :=
  (locusLaw n (gaussianReal 0 v)).map
    (fun ω : (Fin n → ℝ) × (Fin n → Bool) => linkedFounderCopy P ω.2 ω.1)

private theorem founder_reconstruct (z : Fin n → ℝ) :
    reconstructTrait (founderPedigree n) z = z := by
  funext i
  exact reconstructTrait_founder (founderPedigree n) z rfl

theorem perfectly_linked_fixed_coins_tendsto (P : Pedigree n) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) (c : Fin n → Bool)
    (g : BoundedContinuousFunction (Fin n → ℝ) ℝ) :
    Tendsto (fun M => ∫ ω, g (perfectlyLinkedTrait P (∫ x, x ∂ν) M (ω, c))
        ∂(genomeLaw n ν M))
      atTop (𝓝 (∫ z, g (linkedFounderCopy P c z)
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 (variance id ν).toNNReal))) := by
  have h := infinitesimal_pedigree_traits_tendsto_gaussian (founderPedigree n) hν
    (g.compContinuous ⟨linkedFounderCopy P c, continuous_linkedFounderCopy P c⟩)
  change Tendsto
    (fun M => ∫ ω, g (perfectlyLinkedTrait P (∫ x, x ∂ν) M (ω, c)) ∂(genomeLaw n ν M))
    atTop (𝓝 (∫ z, g (linkedFounderCopy P c (reconstructTrait (founderPedigree n) z))
    ∂(Measure.pi fun i => gaussianReal 0
      (segregationVariance (founderPedigree n) (variance id ν) i).toNNReal))) at h
  have hs (i : Fin n) : segregationVariance (founderPedigree n) (variance id ν) i =
      variance id ν := rfl
  simpa only [founder_reconstruct, hs] using h

private theorem integrable_linked_test {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (f : Ω → (Fin n → ℝ)) (hf : Measurable f)
    (g : BoundedContinuousFunction (Fin n → ℝ) ℝ) :
    Integrable (fun ω => g (f ω)) μ := by
  have h := g.integrable (μ.map f)
  exact h.comp_measurable hf

theorem perfectly_linked_pedigree_tendsto (P : Pedigree n) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : MemLp id 2 ν)
    (g : BoundedContinuousFunction (Fin n → ℝ) ℝ) :
    Tendsto (fun M => ∫ ω, g (perfectlyLinkedTrait P (∫ x, x ∂ν) M ω)
        ∂((genomeLaw n ν M).prod
          (Measure.pi fun _ : Fin n => (PMF.uniformOfFintype Bool).toMeasure)))
      atTop (𝓝 (∫ z, g z ∂(perfectlyLinkedGaussian P (variance id ν).toNNReal))) := by
  let m := ∫ x, x ∂ν
  let S (M : ℕ) := perfectlyLinkedTrait P m M
  let L := fun ω : (Fin n → ℝ) × (Fin n → Bool) => linkedFounderCopy P ω.2 ω.1
  let C := Measure.pi fun _ : Fin n => (PMF.uniformOfFintype Bool).toMeasure
  let Q := Measure.pi fun _ : Fin n => gaussianReal 0 (variance id ν).toNNReal
  have hS (M : ℕ) : Measurable (S M) := by
    have hz : Measurable (traitDeviation (founderPedigree n) m M) := by
      apply Measurable.of_eval
      intro i
      have hg (c : Fin n → Bool) : geneFounder (founderPedigree n) c i = i :=
        geneFounder_of_founder (founderPedigree n) c rfl
      simp only [traitDeviation, hg]
      fun_prop
    exact (measurable_linkedFounderCopy P).comp ((hz.comp measurable_fst).prodMk measurable_snd)
  have hM (M : ℕ) :
      (∫ ω, g (S M ω) ∂((genomeLaw n ν M).prod C)) =
        ∑ c, ((PMF.uniformOfFintype (Fin n → Bool)) c).toReal *
          ∫ ω, g (S M (ω, c)) ∂(genomeLaw n ν M) := by
    rw [integral_prod_symm _ (integrable_linked_test _ _ (hS M) g)]
    change (∫ c, (∫ ω, g (S M (ω, c)) ∂(genomeLaw n ν M)) ∂C) = _
    rw [show C = _ from coinLaw_eq_uniform n, PMF.integral_eq_sum]
    rfl
  have hL :
      (∫ z, g z ∂(perfectlyLinkedGaussian P (variance id ν).toNNReal)) =
        ∑ c, ((PMF.uniformOfFintype (Fin n → Bool)) c).toReal *
          ∫ z, g (linkedFounderCopy P c z) ∂Q := by
    have hm : Measurable L := measurable_linkedFounderCopy P
    change (∫ z, g z ∂((Q.prod C).map L)) = _
    rw [integral_map hm.aemeasurable g.continuous.measurable.aestronglyMeasurable,
      integral_prod_symm _ (integrable_linked_test _ _ hm g)]
    change (∫ c, (∫ z, g (linkedFounderCopy P c z) ∂Q) ∂C) = _
    rw [show C = _ from coinLaw_eq_uniform n, PMF.integral_eq_sum]
    rfl
  change Tendsto (fun M => ∫ ω, g (S M ω) ∂((genomeLaw n ν M).prod C)) _ _
  simp only [hM, hL]
  apply tendsto_finsetSum
  intro c _
  exact (perfectly_linked_fixed_coins_tendsto P ν hν c g).const_mul _

theorem perfectly_linked_gaussian_mean (P : Pedigree n) (v : NNReal) (i : Fin n) :
    (∫ z : Fin n → ℝ, z i ∂(perfectlyLinkedGaussian P v)) = 0 := by
  rw [perfectlyLinkedGaussian, integral_map (measurable_linkedFounderCopy P).aemeasurable
    (measurable_pi_apply i).aestronglyMeasurable]
  simpa [linkedFounderCopy, integral_id_gaussianReal] using
    inherited_effect_mean (gaussianReal 0 v) (memLp_id_gaussianReal 2) (fun c => geneFounder P c i)

theorem perfectly_linked_gaussian_covariance (P : Pedigree n) (v : NNReal) (a b : Fin n) :
    cov[fun z : Fin n → ℝ => z a, fun z => z b; perfectlyLinkedGaussian P v] =
      (v : ℝ) * identityByDescent P a b := by
  simp only [covariance, perfectly_linked_gaussian_mean, sub_zero]
  have hm : Measurable (fun z : Fin n → ℝ => z a * z b) := by fun_prop
  rw [perfectlyLinkedGaussian, integral_map (measurable_linkedFounderCopy P).aemeasurable
    hm.aestronglyMeasurable]
  simpa [linkedFounderCopy, integral_id_gaussianReal, variance_id_gaussianReal] using
    inherited_trait_cross P (gaussianReal 0 v) (memLp_id_gaussianReal 2) a b

private theorem gaussian_founder_difference (v : NNReal) {a b : Fin n} (hab : a ≠ b) :
    HasLaw (fun z : Fin n → ℝ => z b - z a) (gaussianReal 0 (v + v))
      (Measure.pi fun _ : Fin n => gaussianReal 0 v) := by
  classical
  let t := fun k : Fin n => (if k = b then (1 : ℝ) else 0) - (if k = a then 1 else 0)
  have hf (z : Fin n → ℝ) : (∑ k, t k * z k) = z b - z a := by
    simp [t, sub_mul, Finset.sum_sub_distrib, ite_mul]
  have hs (k : Fin n) : (t k)^2 * (v : ℝ) =
      (if k = b then (v : ℝ) else 0) + (if k = a then (v : ℝ) else 0) := by
    by_cases hkb : k = b
    · subst k
      simp [t, hab.symm]
    · by_cases hka : k = a
      · subst k
        simp [t, hab]
      · simp [t, hkb, hka]
  have hv : (∑ k, (t k)^2 * (v : ℝ)).toNNReal = v + v := by
    simp [hs, Finset.sum_add_distrib]
  simpa only [hf, hv] using gaussian_product_projection_law (fun _ => v) t

theorem perfectly_linked_contrast_zero_mass (P : Pedigree n) (v : NNReal) (hv : v ≠ 0)
    {a b i : Fin n} (hab : a ≠ b) (ha : P.parents a = none) (hb : P.parents b = none)
    (hi : P.parents i = some (a, b)) :
    ((perfectlyLinkedGaussian P v).map (fun z => z i - z a)) {0} = (2 : ENNReal)⁻¹ := by
  let Q := Measure.pi fun _ : Fin n => gaussianReal 0 v
  let C := Measure.pi fun _ : Fin n => (PMF.uniformOfFintype Bool).toMeasure
  let F := fun ω : (Fin n → ℝ) × (Fin n → Bool) => linkedFounderCopy P ω.2 ω.1
  let d := fun z : Fin n → ℝ => z i - z a
  have hd : Measurable d := by fun_prop
  have hF : Measurable F := measurable_linkedFounderCopy P
  have hz : MeasurableSet ({0} : Set ℝ) := MeasurableSet.singleton _
  change (((Q.prod C).map F).map d) {0} = _
  rw [Measure.map_map hd hF, Measure.map_apply (hd.comp hF) hz,
    Measure.prod_apply_symm ((hd.comp hF) hz)]
  have hdiff : Q {z : Fin n → ℝ | z b - z a = 0} = 0 := by
    have hq := congrArg (fun μ : Measure ℝ => μ {0}) (gaussian_founder_difference v hab).map_eq
    have : NullSingletonClass (gaussianReal 0 (v + v)) :=
      nullSingletonClass_gaussianReal (by simpa using hv)
    rw [Measure.map_apply (by fun_prop) hz, measure_singleton] at hq
    exact hq
  have hsection (c : Fin n → Bool) :
      Q {z : Fin n → ℝ | (d ∘ F) (z, c) ∈ ({0} : Set ℝ)} =
        if c i = true then 1 else 0 := by
    have hg : geneFounder P c i = if c i then a else b := by
      rw [geneFounder, hi]
      split_ifs
      · exact geneFounder_of_founder P c ha
      · exact geneFounder_of_founder P c hb
    simp only [d, Function.comp_apply, F, linkedFounderCopy, geneFounder_of_founder P c ha,
      hg, Set.mem_singleton_iff]
    by_cases hci : c i = true
    · simp [hci]
    · simp [hci, hdiff]
  change (∫⁻ c, Q {z : Fin n → ℝ | (d ∘ F) (z, c) ∈ ({0} : Set ℝ)} ∂C) = _
  simp_rw [hsection]
  have he : Measurable (fun c : Fin n → Bool => c i) := measurable_pi_apply i
  calc
    _ = C ((fun c : Fin n → Bool => c i) ⁻¹' {true}) := by
      rw [← lintegral_indicator_one (he (MeasurableSet.singleton true))]
      apply lintegral_congr
      intro c
      simp [Set.indicator]
    _ = (PMF.uniformOfFintype Bool).toMeasure {true} := by
      rw [← Measure.map_apply he (MeasurableSet.singleton true)]
      exact congrArg (fun μ : Measure Bool => μ {true})
        (measurePreserving_eval (fun _ : Fin n => (PMF.uniformOfFintype Bool).toMeasure) i).map_eq
    _ = _ := by
      rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton true)]
      simp [PMF.uniformOfFintype_apply]

theorem perfectly_linked_gaussian_not_isGaussian (P : Pedigree n) (v : NNReal) (hv : v ≠ 0)
    {a b i : Fin n} (hab : a ≠ b) (ha : P.parents a = none) (hb : P.parents b = none)
    (hi : P.parents i = some (a, b)) :
    ¬ IsGaussian (perfectlyLinkedGaussian P v) := by
  intro h
  let pr (k : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k
  let d := pr i - pr a
  have hm := perfectly_linked_contrast_zero_mass P v hv hab ha hb hi
  change ((perfectlyLinkedGaussian P v).map d) {0} = _ at hm
  rw [h.map_eq_gaussianReal d] at hm
  generalize (∫ z, d z ∂perfectlyLinkedGaussian P v) = m at hm
  generalize (variance d (perfectlyLinkedGaussian P v)).toNNReal = s at hm
  by_cases hs : s = 0
  · rw [hs, gaussianReal_zero_var, Measure.dirac_apply' _ (MeasurableSet.singleton (0 : ℝ))] at hm
    by_cases h0 : m = 0
    · have hm' : (1 : ENNReal) = 2⁻¹ := by simpa [h0] using hm
      have hreal := congrArg ENNReal.toReal hm'
      norm_num [ENNReal.toReal_inv] at hreal
    · have hm' : (0 : ENNReal) = 2⁻¹ := by simpa [h0] using hm
      have hreal := congrArg ENNReal.toReal hm'
      norm_num [ENNReal.toReal_inv] at hreal
  · have := nullSingletonClass_gaussianReal (μ := m) hs
    rw [measure_singleton] at hm
    have hreal := congrArg ENNReal.toReal hm
    norm_num [ENNReal.toReal_inv] at hreal

theorem exists_perfect_linkage_not_isGaussian (v : NNReal) (hv : v ≠ 0) :
    ∃ P : Pedigree 3, ¬ IsGaussian (perfectlyLinkedGaussian P v) := by
  let P : Pedigree 3 :=
    ⟨fun i => if i = 2 then some (0, 1) else none, by
      intro i p hp
      by_cases hi : i = 2
      · subst i
        have h : (0, 1) = p := by simpa using hp
        subst p
        decide
      · simp [hi] at hp⟩
  exact ⟨P, perfectly_linked_gaussian_not_isGaussian P v hv
    (a := 0) (b := 1) (i := 2) (by decide) rfl rfl rfl⟩

end Rhone.Statistics
