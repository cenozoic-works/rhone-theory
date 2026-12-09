/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.MohleSagitov.XiGenerator.FiniteGeneratorCubature
public import Rhone.Probability.Cubature.MeasurableCarrierCubature

/-! # Exact finite Xi generators with atoms on a specified carrier -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory Finset Rhone.Probability MohleSagitov MohleSagitov.XiExpansion
open scoped ENNReal NNReal

private theorem xiQ_eq_carrier_test_integral {n : ℕ} (μ : FiniteMeasure RankedSimplex)
    (π σ : Finpartition (univ : Finset (Fin n))) :
    (xiPartitionChain ((μ : Measure RankedSimplex).map simplexToMass)).Q π σ =
      ∫ x, xiPaintboxQTest π σ x ∂(μ : Measure RankedSimplex) := by
  change (∫ p, xiPaintboxQ p π σ ∂(μ : Measure RankedSimplex).map simplexToMass) = _
  exact integral_map measurable_simplexToMass.aemeasurable
    (measurable_xiPaintboxQ π σ).aestronglyMeasurable

private theorem integrable_xiPaintboxQTest_finiteMeasure {n : ℕ}
    (π σ : Finpartition (univ : Finset (Fin n))) (μ : FiniteMeasure RankedSimplex) :
    Integrable (xiPaintboxQTest π σ) (μ : Measure RankedSimplex) :=
  (xiPaintboxQTest π σ).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Source: schweinsberg2000, Thm. 2, eq. (11). -/
theorem exists_atomicXiSource_finite_generators_of_ae_mem
    (μ : FiniteMeasure RankedSimplex) (b : ℕ) {S : Set RankedSimplex}
    (hS : ∀ᵐ x ∂(μ : Measure RankedSimplex), x ∈ S) :
    ∃ (m : ℕ), m ≤ XiGeneratorAtomBound b ∧
      ∃ (x : Fin m → S) (w : Fin m → ℝ≥0), (∀ i, 0 < w i) ∧
        (atomicXiSource (Subtype.val ∘ x) w : Measure RankedSimplex) Set.univ =
          (μ : Measure RankedSimplex) Set.univ ∧
        ∀ n ≤ b, (xiPartitionChain (α := Fin n)
          ((atomicXiSource (Subtype.val ∘ x) w : Measure RankedSimplex).map simplexToMass)).Q =
          (xiPartitionChain (α := Fin n) ((μ : Measure RankedSimplex).map simplexToMass)).Q := by
  let V (p : RankedSimplex) (i : XiGeneratorCoordinate b) := xiPaintboxQTest i.2.1 i.2.2 p
  have hV : Continuous V := continuous_pi fun i => (xiPaintboxQTest i.2.1 i.2.2).continuous
  have hI : Integrable V (μ : Measure RankedSimplex) :=
    hV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace V)
  obtain ⟨m, hm, x, w, hw, hsum, hmoment⟩ :=
    exists_positive_finite_measure_cubature_of_integrable_ae_mem (μ : Measure RankedSimplex) V hI hS
  let A := atomicXiSource (Subtype.val ∘ x) w
  refine ⟨m, hm, x, w, hw, ?_, ?_⟩
  · change (A : Measure RankedSimplex) Set.univ = (μ : Measure RankedSimplex) Set.univ
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    have he := integral_atomicXiSource (Subtype.val ∘ x) w (fun _ => 1)
    simp only [integral_const, measureReal_def, smul_eq_mul, mul_one] at he
    exact he.trans hsum
  · intro n hn
    ext π σ
    change (xiPartitionChain ((A : Measure RankedSimplex).map simplexToMass)).Q π σ =
      (xiPartitionChain ((μ : Measure RankedSimplex).map simplexToMass)).Q π σ
    rw [xiQ_eq_carrier_test_integral, xiQ_eq_carrier_test_integral, integral_atomicXiSource]
    let i : XiGeneratorCoordinate b := ⟨⟨n, Nat.lt_succ_of_le hn⟩, π, σ⟩
    have he := (ContinuousLinearMap.proj i : (XiGeneratorCoordinate b → ℝ) →L[ℝ] ℝ)
      |>.integral_comp_comm hI
    change (∫ p, V p i ∂(μ : Measure RankedSimplex)) = (∫ p, V p ∂(μ : Measure RankedSimplex)) i
      at he
    change (∑ j, (w j : ℝ) * V (x j) i) = ∫ p, V p i ∂(μ : Measure RankedSimplex)
    rw [he]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hmoment i

/-- Source: schweinsberg2000, Thm. 2, eq. (11). -/
theorem exists_atomicXiSource_finite_generators_preserving_atom_of_ae_mem
    (μ : FiniteMeasure RankedSimplex) (b : ℕ) (a : RankedSimplex) {S : Set RankedSimplex}
    (ha : a ∉ S) (hS : ∀ᵐ x ∂((μ : Measure RankedSimplex).restrict {a}ᶜ), x ∈ S) :
    ∃ (m : ℕ), m ≤ XiGeneratorAtomBound b ∧
      ∃ (x : Fin m → S) (w : Fin m → ℝ≥0), (∀ i, 0 < w i) ∧
        let A := (atomicXiSource (Subtype.val ∘ x) w : Measure RankedSimplex) +
          (μ : Measure RankedSimplex).restrict {a}
        A {a} = (μ : Measure RankedSimplex) {a} ∧
        A Set.univ = (μ : Measure RankedSimplex) Set.univ ∧
        ∀ n ≤ b, (xiPartitionChain (α := Fin n) (A.map simplexToMass)).Q =
          (xiPartitionChain (α := Fin n) ((μ : Measure RankedSimplex).map simplexToMass)).Q := by
  classical
  let ν : FiniteMeasure RankedSimplex :=
    ⟨(μ : Measure RankedSimplex).restrict {a}ᶜ, inferInstance⟩
  let η : FiniteMeasure RankedSimplex :=
    ⟨(μ : Measure RankedSimplex).restrict {a}, inferInstance⟩
  have hsplit : (ν : Measure RankedSimplex) + (η : Measure RankedSimplex) = μ := by
    change (μ : Measure RankedSimplex).restrict {a}ᶜ + (μ : Measure RankedSimplex).restrict {a} = _
    simpa only [compl_compl] using
      (Measure.restrict_add_restrict_compl (μ := (μ : Measure RankedSimplex))
        (measurableSet_singleton a).compl)
  obtain ⟨m, hm, x, w, hw, hmass, hQ⟩ :=
    exists_atomicXiSource_finite_generators_of_ae_mem ν b hS
  let W := atomicXiSource (Subtype.val ∘ x) w
  have hnull : (W : Measure RankedSimplex) {a} = 0 := by
    change (∑ i, (w i : ℝ≥0∞) • Measure.dirac (x i).val) {a} = 0
    rw [Measure.finsetSum_apply _ _ {a}]
    apply Finset.sum_eq_zero
    intro i _
    have hi : (x i).val ≠ a := fun he => ha (he ▸ (x i).property)
    simp [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton a), hi]
  refine ⟨m, hm, x, w, hw, ?_, ?_, ?_⟩
  · change ((W : Measure RankedSimplex) + (η : Measure RankedSimplex)) {a} = _
    rw [Measure.add_apply, hnull, zero_add]
    exact (Measure.restrict_apply (measurableSet_singleton a)).trans (by rw [Set.inter_self])
  · change ((W : Measure RankedSimplex) + (η : Measure RankedSimplex)) Set.univ = _
    rw [Measure.add_apply, hmass, ← Measure.add_apply, hsplit]
  · intro n hn
    ext π σ
    let M : FiniteMeasure RankedSimplex :=
      ⟨(W : Measure RankedSimplex) + (η : Measure RankedSimplex), inferInstance⟩
    change (xiPartitionChain ((M : Measure RankedSimplex).map simplexToMass)).Q π σ = _
    rw [xiQ_eq_carrier_test_integral, xiQ_eq_carrier_test_integral]
    change (∫ p, xiPaintboxQTest π σ p
      ∂((W : Measure RankedSimplex) + (η : Measure RankedSimplex))) =
      ∫ p, xiPaintboxQTest π σ p ∂(μ : Measure RankedSimplex)
    conv_rhs => rw [← hsplit]
    rw [integral_add_measure (integrable_xiPaintboxQTest_finiteMeasure π σ W)
      (integrable_xiPaintboxQTest_finiteMeasure π σ η),
      integral_add_measure (integrable_xiPaintboxQTest_finiteMeasure π σ ν)
      (integrable_xiPaintboxQTest_finiteMeasure π σ η)]
    have he := congrFun (congrFun (hQ n hn) π) σ
    change (xiPartitionChain ((W : Measure RankedSimplex).map simplexToMass)).Q π σ =
      (xiPartitionChain ((ν : Measure RankedSimplex).map simplexToMass)).Q π σ at he
    rw [xiQ_eq_carrier_test_integral, xiQ_eq_carrier_test_integral] at he
    rw [he]

/-- Source: schweinsberg2000, Thm. 2, eq. (11). -/
theorem exists_atomicXiSource_finite_generators_preserving_atom_general
    (μ : FiniteMeasure RankedSimplex) (b : ℕ) (a : RankedSimplex) :
    ∃ (m : ℕ), m ≤ XiGeneratorAtomBound b ∧
      ∃ (x : Fin m → ({a}ᶜ : Set RankedSimplex)) (w : Fin m → ℝ≥0), (∀ i, 0 < w i) ∧
        let A := (atomicXiSource (Subtype.val ∘ x) w : Measure RankedSimplex) +
          (μ : Measure RankedSimplex).restrict {a}
        A {a} = (μ : Measure RankedSimplex) {a} ∧
        A Set.univ = (μ : Measure RankedSimplex) Set.univ ∧
        ∀ n ≤ b, (xiPartitionChain (α := Fin n) (A.map simplexToMass)).Q =
          (xiPartitionChain (α := Fin n) ((μ : Measure RankedSimplex).map simplexToMass)).Q :=
  exists_atomicXiSource_finite_generators_preserving_atom_of_ae_mem μ b a
    (by simp) (ae_restrict_mem (measurableSet_singleton a).compl)

end Rhone.Coalescent.ExchangeablePartition
