/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Xi.SourceWeakContinuity
public import Rhone.Probability.Cubature.CompactConvexCubature

/-! # One atomic Xi source for every generator through a finite sample bound -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory Finset Rhone.Probability MohleSagitov MohleSagitov.XiExpansion
open scoped ENNReal NNReal Topology

abbrev XiGeneratorCoordinate (b : ℕ) :=
  Σ k : Fin (b + 1),
    Finpartition (univ : Finset (Fin k.val)) × Finpartition (univ : Finset (Fin k.val))

noncomputable abbrev XiGeneratorAtomBound (b : ℕ) :=
  Module.finrank ℝ (XiGeneratorCoordinate b → ℝ) + 1

theorem xiGeneratorAtomBound_eq (b : ℕ) :
    XiGeneratorAtomBound b = Fintype.card (XiGeneratorCoordinate b) + 1 := by
  exact congrArg (· + 1) (Module.finrank_fintype_fun_eq_card ℝ)

noncomputable def atomicXiSource {m : ℕ} (x : Fin m → RankedSimplex) (w : Fin m → ℝ≥0) :
    FiniteMeasure RankedSimplex :=
  ⟨∑ i, w i • Measure.dirac (x i), inferInstance⟩

theorem integral_atomicXiSource {m : ℕ} (x : Fin m → RankedSimplex) (w : Fin m → ℝ≥0)
    (f : RankedSimplex → ℝ) :
    (∫ p, f p ∂(atomicXiSource x w : Measure RankedSimplex)) = ∑ i, (w i : ℝ) * f (x i) := by
  change (∫ p, f p ∂(∑ i, (w i : ℝ≥0∞) • Measure.dirac (x i))) = _
  rw [integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.coe_toReal, smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by finiteness)).smul_measure ENNReal.coe_ne_top

private theorem xiQ_eq_test_integral {n : ℕ} (μ : FiniteMeasure RankedSimplex)
    (π σ : Finpartition (univ : Finset (Fin n))) :
    (xiPartitionChain ((μ : Measure RankedSimplex).map simplexToMass)).Q π σ =
      ∫ x, xiPaintboxQTest π σ x ∂(μ : Measure RankedSimplex) := by
  change (∫ p, xiPaintboxQ p π σ ∂(μ : Measure RankedSimplex).map simplexToMass) = _
  exact integral_map measurable_simplexToMass.aemeasurable
    (measurable_xiPaintboxQ π σ).aestronglyMeasurable

theorem exists_atomicXiSource_from_continuous {X : Type*} [Nonempty X]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (φ : X → RankedSimplex) (hφ : Continuous φ) (b : ℕ) :
    ∃ (x : Fin (XiGeneratorAtomBound b) → X)
      (w : Fin (XiGeneratorAtomBound b) → ℝ≥0),
      (atomicXiSource (φ ∘ x) w : Measure RankedSimplex) Set.univ = μ Set.univ ∧
      ∀ n ≤ b, (xiPartitionChain (α := Fin n)
        ((atomicXiSource (φ ∘ x) w : Measure RankedSimplex).map simplexToMass)).Q =
        (xiPartitionChain (α := Fin n) ((μ.map φ).map simplexToMass)).Q := by
  classical
  let v (x : X) (i : XiGeneratorCoordinate b) := xiPaintboxQTest i.2.1 i.2.2 (φ x)
  have hv : Continuous v := continuous_pi fun i =>
    (xiPaintboxQTest i.2.1 i.2.2).continuous.comp hφ
  obtain ⟨x, w, hsum, hmoment⟩ := exists_finite_measure_cubature_of_continuous μ v hv
  refine ⟨x, w, ?_, ?_⟩
  · apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    have he := integral_atomicXiSource (φ ∘ x) w (fun _ => 1)
    simp only [integral_const, measureReal_def, smul_eq_mul, mul_one] at he
    exact he.trans hsum
  · intro k hk
    ext π σ
    let M : FiniteMeasure RankedSimplex := ⟨μ.map φ, inferInstance⟩
    change _ = (xiPartitionChain ((M : Measure RankedSimplex).map simplexToMass)).Q π σ
    rw [xiQ_eq_test_integral, xiQ_eq_test_integral, integral_atomicXiSource]
    change _ = ∫ p, xiPaintboxQTest π σ p ∂(μ.map φ)
    rw [integral_map hφ.measurable.aemeasurable
      (xiPaintboxQTest π σ).continuous.measurable.aestronglyMeasurable]
    let i : XiGeneratorCoordinate b := ⟨⟨k, Nat.lt_succ_of_le hk⟩, π, σ⟩
    have hInt : Integrable v μ :=
      hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace v)
    have hp := (ContinuousLinearMap.proj i : (XiGeneratorCoordinate b → ℝ) →L[ℝ] ℝ)
      |>.integral_comp_comm hInt
    change (∫ p, v p i ∂μ) = (∫ p, v p ∂μ) i at hp
    change (∑ j, (w j : ℝ) * v (x j) i) = ∫ p, v p i ∂μ
    rw [hp]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hmoment i

/-- Source: schweinsberg2000, Thm. 2, eq. (11). -/
theorem exists_atomicXiSource_finite_generators (μ : FiniteMeasure RankedSimplex) (b : ℕ) :
    ∃ (x : Fin (XiGeneratorAtomBound b) → RankedSimplex)
      (w : Fin (XiGeneratorAtomBound b) → ℝ≥0),
      (atomicXiSource x w : Measure RankedSimplex) Set.univ = (μ : Measure RankedSimplex) Set.univ ∧
      ∀ n ≤ b, (xiPartitionChain (α := Fin n)
        ((atomicXiSource x w : Measure RankedSimplex).map simplexToMass)).Q =
        (xiPartitionChain (α := Fin n) ((μ : Measure RankedSimplex).map simplexToMass)).Q := by
  let : Nonempty RankedSimplex := ⟨zeroSimplex⟩
  simpa only [Function.id_comp, Measure.map_id] using
    exists_atomicXiSource_from_continuous (μ : Measure RankedSimplex) id continuous_id b

theorem exists_atomicXiSource_finite_generators_of_compact
    (μ : FiniteMeasure RankedSimplex) (b : ℕ) {K : Set RankedSimplex}
    (hK : IsCompact K) (hNonempty : K.Nonempty) (hfull : (μ : Measure RankedSimplex) Kᶜ = 0) :
    ∃ (x : Fin (XiGeneratorAtomBound b) → K) (w : Fin (XiGeneratorAtomBound b) → ℝ≥0),
      (atomicXiSource (Subtype.val ∘ x) w : Measure RankedSimplex) Set.univ =
        (μ : Measure RankedSimplex) Set.univ ∧
      ∀ n ≤ b, (xiPartitionChain (α := Fin n)
        ((atomicXiSource (Subtype.val ∘ x) w : Measure RankedSimplex).map simplexToMass)).Q =
        (xiPartitionChain (α := Fin n) ((μ : Measure RankedSimplex).map simplexToMass)).Q := by
  let : Nonempty K := hNonempty.to_subtype
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ν := (μ : Measure RankedSimplex).comap (Subtype.val : K → RankedSimplex)
  have hmap : ν.map Subtype.val = (μ : Measure RankedSimplex) := by
    change ((μ : Measure RankedSimplex).comap (Subtype.val : K → RankedSimplex)).map _ = _
    rw [map_comap_subtype_coe hK.isClosed.measurableSet,
      Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hfull)]
  have hmass : ν Set.univ = (μ : Measure RankedSimplex) Set.univ := by
    rw [← hmap, Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ]
  obtain ⟨x, w, hw, hQ⟩ :=
    exists_atomicXiSource_from_continuous ν Subtype.val continuous_subtype_val b
  refine ⟨x, w, hw.trans hmass, fun n hn => ?_⟩
  ext π σ
  have he := congrFun (congrFun (hQ n hn) π) σ
  change (∫ p, xiPaintboxQ p π σ ∂_) =
    ∫ p, xiPaintboxQ p π σ ∂((ν.map Subtype.val).map simplexToMass) at he
  change (∫ p, xiPaintboxQ p π σ ∂_) =
    ∫ p, xiPaintboxQ p π σ ∂((μ : Measure RankedSimplex).map simplexToMass)
  rw [hmap] at he
  exact he

theorem atomicXiSource_apply_range {m : ℕ} (x : Fin m → RankedSimplex) (w : Fin m → ℝ≥0) :
    (atomicXiSource x w : Measure RankedSimplex) (Set.range x) =
      (atomicXiSource x w : Measure RankedSimplex) Set.univ := by
  have h : MeasurableSet (Set.range x) := (Set.finite_range x).measurableSet
  change (∑ i, w i • Measure.dirac (x i)) (Set.range x) =
    (∑ i, w i • Measure.dirac (x i)) Set.univ
  rw [Measure.finsetSum_apply _ _ _, Measure.finsetSum_apply _ _ _]
  exact sum_congr rfl fun i _ => by
    have hi : x i ∈ Set.range x := Set.mem_range_self i
    simp [Measure.smul_apply, Measure.dirac_apply' _ h, hi]

theorem exists_atomicXiSource_finite_generators_preserving_atom
    (μ : FiniteMeasure RankedSimplex) (b : ℕ) (a : RankedSimplex) {K : Set RankedSimplex}
    (hK : IsCompact K) (hNonempty : K.Nonempty) (ha : a ∉ K)
    (hfull : ((μ : Measure RankedSimplex).restrict ({a}ᶜ : Set RankedSimplex)) Kᶜ = 0) :
    ∃ (x : Fin (XiGeneratorAtomBound b) → K) (w : Fin (XiGeneratorAtomBound b) → ℝ≥0),
      let A := (atomicXiSource (Subtype.val ∘ x) w : Measure RankedSimplex) +
        (μ : Measure RankedSimplex).restrict {a}
      A {a} = (μ : Measure RankedSimplex) {a} ∧
      A Set.univ = (μ : Measure RankedSimplex) Set.univ ∧
      ∀ n ≤ b, (xiPartitionChain (α := Fin n) (A.map simplexToMass)).Q =
        (xiPartitionChain (α := Fin n) ((μ : Measure RankedSimplex).map simplexToMass)).Q := by
  classical
  let ν : FiniteMeasure RankedSimplex :=
    ⟨(μ : Measure RankedSimplex).restrict ({a}ᶜ : Set RankedSimplex), inferInstance⟩
  let η : FiniteMeasure RankedSimplex := ⟨(μ : Measure RankedSimplex).restrict {a}, inferInstance⟩
  have hsplit : (ν : Measure RankedSimplex) + (η : Measure RankedSimplex) = μ := by
    change (μ : Measure RankedSimplex).restrict {a}ᶜ + (μ : Measure RankedSimplex).restrict {a} = _
    simpa only [compl_compl] using
      (Measure.restrict_add_restrict_compl (μ := (μ : Measure RankedSimplex))
        (measurableSet_singleton a).compl)
  obtain ⟨x, w, hw, hQ⟩ :=
    exists_atomicXiSource_finite_generators_of_compact ν b hK hNonempty hfull
  let W := atomicXiSource (Subtype.val ∘ x) w
  have hnull : (W : Measure RankedSimplex) {a} = 0 := by
    change (∑ i, (w i : ℝ≥0∞) • Measure.dirac (x i).val) {a} = 0
    rw [Measure.finsetSum_apply _ _ {a}]
    apply Finset.sum_eq_zero
    intro i _
    have hi : (x i).val ≠ a := fun he => ha (he ▸ (x i).property)
    simp [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton a), hi]
  refine ⟨x, w, ?_, ?_, ?_⟩
  · change ((W : Measure RankedSimplex) + (η : Measure RankedSimplex)) {a} = _
    rw [Measure.add_apply, hnull, zero_add]
    exact (Measure.restrict_apply (measurableSet_singleton a)).trans (by rw [Set.inter_self])
  · change ((W : Measure RankedSimplex) + (η : Measure RankedSimplex)) Set.univ = _
    rw [Measure.add_apply, hw, ← Measure.add_apply, hsplit]
  · intro n hn
    ext π σ
    let M : FiniteMeasure RankedSimplex :=
      ⟨(W : Measure RankedSimplex) + (η : Measure RankedSimplex), inferInstance⟩
    change (xiPartitionChain ((M : Measure RankedSimplex).map simplexToMass)).Q π σ = _
    rw [xiQ_eq_test_integral, xiQ_eq_test_integral]
    change (∫ p, xiPaintboxQTest π σ p
      ∂((W : Measure RankedSimplex) + (η : Measure RankedSimplex))) =
      ∫ p, xiPaintboxQTest π σ p ∂(μ : Measure RankedSimplex)
    have hInt (ζ : FiniteMeasure RankedSimplex) :
        Integrable (xiPaintboxQTest π σ) (ζ : Measure RankedSimplex) :=
      (xiPaintboxQTest π σ).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    conv_rhs => rw [← hsplit]
    rw [integral_add_measure (hInt W) (hInt η), integral_add_measure (hInt ν) (hInt η)]
    have he := congrFun (congrFun (hQ n hn) π) σ
    change (xiPartitionChain ((W : Measure RankedSimplex).map simplexToMass)).Q π σ =
      (xiPartitionChain ((ν : Measure RankedSimplex).map simplexToMass)).Q π σ at he
    rw [xiQ_eq_test_integral, xiQ_eq_test_integral] at he
    rw [he]

theorem exists_distinct_atomicXiSource_finite_generators_of_diffuse
    (μ : FiniteMeasure RankedSimplex) (hμ : ∀ p, (μ : Measure RankedSimplex) {p} = 0)
    (hmass : (μ : Measure RankedSimplex) Set.univ ≠ 0) (b : ℕ) :
    ∃ (x : Fin (XiGeneratorAtomBound b) → RankedSimplex)
      (w : Fin (XiGeneratorAtomBound b) → ℝ≥0),
      atomicXiSource x w ≠ μ ∧
      (atomicXiSource x w : Measure RankedSimplex) Set.univ = (μ : Measure RankedSimplex) Set.univ ∧
      ∀ n ≤ b, (xiPartitionChain (α := Fin n)
        ((atomicXiSource x w : Measure RankedSimplex).map simplexToMass)).Q =
        (xiPartitionChain (α := Fin n) ((μ : Measure RankedSimplex).map simplexToMass)).Q := by
  obtain ⟨x, w, he, hQ⟩ := exists_atomicXiSource_finite_generators μ b
  refine ⟨x, w, ?_, he, hQ⟩
  intro h
  have hnull : (μ : Measure RankedSimplex) (Set.range x) = 0 := by
    rw [show Set.range x = ⋃ i, {x i} by ext p; simp [eq_comm]]
    exact measure_iUnion_null (fun i => hμ (x i))
  have hfull := (atomicXiSource_apply_range x w).trans he
  rw [h, hnull] at hfull
  exact hmass hfull.symm

end Rhone.Coalescent.ExchangeablePartition
