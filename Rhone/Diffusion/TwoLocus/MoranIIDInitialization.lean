/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.MoranTraceEntropy
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Independent finite-population sampling from two-locus frequencies -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

variable {N KA KB : ℕ}

noncomputable def moranGameteSamplingMeasure (x : gameteSimplex KA KB) :
    Measure (Fin KA × Fin KB) :=
  (PMF.ofFintype (fun g => ENNReal.ofReal (x.val g)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun g _ => x.property.1 g), x.property.2,
      ENNReal.ofReal_one])).toMeasure

instance (x : gameteSimplex KA KB) : IsProbabilityMeasure (moranGameteSamplingMeasure x) :=
  inferInstanceAs (IsProbabilityMeasure (PMF.toMeasure (_ : PMF (Fin KA × Fin KB))))

theorem moranGameteSamplingMeasure_singleton (x : gameteSimplex KA KB) (g : Fin KA × Fin KB) :
    moranGameteSamplingMeasure x {g} = ENNReal.ofReal (x.val g) := by
  rw [moranGameteSamplingMeasure, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  rfl

noncomputable def moranSamplePopulation (N : ℕ) :
    Kernel (gameteSimplex KA KB) (MoranPopulation N KA KB) := by
  classical
  refine ⟨fun x => Measure.pi (fun _ : Fin N => moranGameteSamplingMeasure x), ?_⟩
  rw [Measure.measurable_measure]
  intro A hA
  let s := (Set.toFinite A).toFinset
  have hs : (s : Set (MoranPopulation N KA KB)) = A := (Set.toFinite A).coe_toFinset
  rw [← hs]
  simp only [← sum_measure_singleton, Measure.pi_singleton, moranGameteSamplingMeasure_singleton]
  exact Finset.measurable_sum _ fun v _ => Finset.measurable_prod _ fun j _ =>
    ((continuous_apply (v j)).comp continuous_subtype_val).measurable.ennreal_ofReal

instance (N : ℕ) : IsMarkovKernel (moranSamplePopulation (KA := KA) (KB := KB) N) :=
  ⟨fun x => by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin N => moranGameteSamplingMeasure x))
    infer_instance⟩

theorem moranSamplePopulation_match (x : gameteSimplex KA KB)
    (S : Finset (Fin N)) (v : MoranPopulation N KA KB) :
    moranSamplePopulation N x (moranMatch S v) = ∏ j ∈ S, ENNReal.ofReal (x.val (v j)) := by
  change Measure.pi (fun _ : Fin N => moranGameteSamplingMeasure x)
    ((S : Set (Fin N)).pi (fun j => {v j})) = _
  rw [Measure.pi_pi_finset]
  simp only [moranGameteSamplingMeasure_singleton]

theorem moranSamplePopulation_mixed_match_lower
    (π : Measure (gameteSimplex KA KB)) [IsProbabilityMeasure π]
    (S : Finset (Fin N)) (v : MoranPopulation N KA KB) {ε : ℝ} (hε : 0 ≤ ε) :
    ENNReal.ofReal (ε ^ S.card) * π {x | ∀ g, ε ≤ x.val g} ≤
      (moranSamplePopulation N ∘ₘ π) (moranMatch S v) := by
  let E : Set (gameteSimplex KA KB) := {x | ∀ g, ε ≤ x.val g}
  have hE : MeasurableSet E := by
    let xg (g : Fin KA × Fin KB) : gameteSimplex KA KB → ℝ := fun x => x.val g
    have he : E = ⋂ g, {x | ε ≤ xg g x} := by
      ext x
      simp [E, xg]
    rw [he]
    exact MeasurableSet.iInter fun g => measurableSet_le measurable_const
      (((continuous_apply g).comp continuous_subtype_val).measurable)
  rw [Measure.bind_apply (MeasurableSet.of_discrete) (moranSamplePopulation N).aemeasurable]
  change ENNReal.ofReal (ε ^ S.card) * π E ≤ _
  rw [← setLIntegral_const, ← lintegral_indicator hE]
  apply lintegral_mono
  intro x
  change E.indicator (fun _ => ENNReal.ofReal (ε ^ S.card)) x ≤
    moranSamplePopulation N x (moranMatch S v)
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx, moranSamplePopulation_match]
    rw [ENNReal.ofReal_pow hε, ← Finset.prod_const]
    exact Finset.prod_le_prod fun j _ => ENNReal.ofReal_le_ofReal (hx (v j))
  · rw [indicator_of_notMem hx]
    exact bot_le

end Rhone.Diffusion
