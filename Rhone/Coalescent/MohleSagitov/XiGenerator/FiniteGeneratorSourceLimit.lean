/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.MohleSagitov.XiGenerator.CarrierFiniteGeneratorCubature
public import Rhone.Coalescent.Xi.Uniqueness
public import Rhone.Coalescent.Xi.CanningsRealizationLimit
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Weak source limits from finite Xi generators -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory Filter Topology MohleSagitov.XiExpansion
open scoped NNReal ENNReal

theorem tendsto_iff_tendsto_xiFiniteGenerators_of_bounded_mass
    {I : Type*} {l : Filter I} [l.NeBot] {ν : I → FiniteMeasure RankedSimplex}
    (μ : FiniteMeasure RankedSimplex) {C : ℝ≥0}
    (hC : ∀ᶠ i in l, (ν i).mass ≤ C) :
    Tendsto ν l (𝓝 μ) ↔
      ∀ n : ℕ, Tendsto (fun i =>
        (xiPartitionChain (α := Fin n) ((ν i : Measure _).map simplexToMass)).Q)
        l (𝓝 (xiPartitionChain (α := Fin n) ((μ : Measure _).map simplexToMass)).Q) := by
  refine ⟨fun h n => tendsto_xiPartitionChain_Q_map_simplexToMass h, fun hQ => ?_⟩
  have hK := isCompact_setOfPred_finiteMeasure_le_of_compactSpace RankedSimplex C
  apply hK.tendsto_nhds_of_unique_mapClusterPt hC
  intro F _ hF
  have heq : ((F : Measure _).map simplexToMass) = (μ : Measure _).map simplexToMass := by
    apply xiPartitionChain_measure_injective_of_fin
    intro n
    let G (ξ : FiniteMeasure RankedSimplex) :=
      (xiPartitionChain (α := Fin n) ((ξ : Measure _).map simplexToMass)).Q
    have hc : Continuous G :=
      continuous_iff_continuousAt.2 fun ξ => tendsto_xiPartitionChain_Q_map_simplexToMass
        (μ := ξ) tendsto_id
    have hr : Tendsto G (Filter.map ν l) (𝓝 (G μ)) := by
      rw [tendsto_map'_iff]
      exact hQ n
    exact eq_of_nhds_neBot (hF.map hc.continuousAt hr)
  apply FiniteMeasure.toMeasure_injective
  have hback := congrArg (Measure.map massToSimplex) heq
  have hcomp : massToSimplex ∘ simplexToMass = id := funext massToSimplex_simplexToMass
  simpa [Measure.map_map measurable_massToSimplex measurable_simplexToMass, hcomp] using hback

theorem xiFiniteGenerator_two_pair_eq_mass (μ : FiniteMeasure RankedSimplex) :
    (xiPartitionChain (α := Fin 2) ((μ : Measure _).map simplexToMass)).Q ⊥ ⊤ =
      (μ.mass : ℝ) := by
  change (∫ p, xiPaintboxQ (α := Fin 2) p ⊥ ⊤ ∂((μ : Measure _).map simplexToMass)) = _
  simp only [xiPaintboxQ_two_pair, integral_const, measureReal_def, smul_eq_mul, mul_one,
    Measure.map_apply measurable_simplexToMass MeasurableSet.univ, Set.preimage_univ,
    ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]

theorem tendsto_iff_tendsto_xiFiniteGenerators
    {I : Type*} {l : Filter I} [l.NeBot] {ν : I → FiniteMeasure RankedSimplex}
    (μ : FiniteMeasure RankedSimplex) :
    Tendsto ν l (𝓝 μ) ↔
      ∀ n : ℕ, Tendsto (fun i =>
        (xiPartitionChain (α := Fin n) ((ν i : Measure _).map simplexToMass)).Q)
        l (𝓝 (xiPartitionChain (α := Fin n) ((μ : Measure _).map simplexToMass)).Q) := by
  refine ⟨fun h n => tendsto_xiPartitionChain_Q_map_simplexToMass h, fun hQ => ?_⟩
  have hmass : Tendsto (fun i => ((ν i).mass : ℝ)) l (𝓝 (μ.mass : ℝ)) := by
    simpa only [xiFiniteGenerator_two_pair_eq_mass] using
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hQ 2) ⊥) ⊤)
  have hC : ∀ᶠ i in l, (ν i).mass ≤ μ.mass + 1 := by
    have hlt : (μ.mass : ℝ) < μ.mass + 1 := by linarith
    filter_upwards [hmass.eventually (eventually_lt_nhds hlt)] with i hi
    exact NNReal.coe_le_coe.mp (by simpa only [NNReal.coe_add, NNReal.coe_one] using hi.le)
  exact (tendsto_iff_tendsto_xiFiniteGenerators_of_bounded_mass μ hC).2 hQ

theorem exists_atomicXiSource_sequence_preserving_atom (μ : FiniteMeasure RankedSimplex)
    (a : RankedSimplex) :
    ∃ (m : ℕ → ℕ) (x : ∀ b, Fin (m b) → ({a}ᶜ : Set RankedSimplex))
      (w : ∀ b, Fin (m b) → ℝ≥0),
      let ν (b : ℕ) : FiniteMeasure RankedSimplex :=
        ⟨(atomicXiSource (Subtype.val ∘ x b) (w b) : Measure RankedSimplex) +
          (μ : Measure RankedSimplex).restrict {a}, inferInstance⟩
      (∀ b, m b ≤ XiGeneratorAtomBound b) ∧
      (∀ b i, 0 < w b i) ∧
      (∀ b, (ν b : Measure RankedSimplex) {a} = (μ : Measure RankedSimplex) {a}) ∧
      (∀ b, (ν b).mass = μ.mass) ∧
      (∀ b n, n ≤ b →
        (xiPartitionChain (α := Fin n) ((ν b : Measure _).map simplexToMass)).Q =
          (xiPartitionChain (α := Fin n) ((μ : Measure _).map simplexToMass)).Q) ∧
      Tendsto ν atTop (𝓝 μ) := by
  classical
  choose m hm x w hw ha hmass hQ using
    fun b => exists_atomicXiSource_finite_generators_preserving_atom_general μ b a
  let ν (b : ℕ) : FiniteMeasure RankedSimplex :=
    ⟨(atomicXiSource (Subtype.val ∘ x b) (w b) : Measure RankedSimplex) +
      (μ : Measure RankedSimplex).restrict {a}, inferInstance⟩
  have hm' (b : ℕ) : (ν b).mass = μ.mass := by
    apply ENNReal.coe_injective
    rw [FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass]
    change ((atomicXiSource (Subtype.val ∘ x b) (w b) : Measure RankedSimplex) +
      (μ : Measure RankedSimplex).restrict {a}) Set.univ = (μ : Measure RankedSimplex) Set.univ
    exact hmass b
  refine ⟨m, x, w, hm, hw, ha, hm', hQ, ?_⟩
  refine (tendsto_iff_tendsto_xiFiniteGenerators_of_bounded_mass μ
    (Eventually.of_forall fun b => (hm' b).le)).2 fun n => ?_
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun b hb => (hQ b n hb).symm)

end Rhone.Coalescent.ExchangeablePartition
