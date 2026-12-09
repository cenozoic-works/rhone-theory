/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ExchangeablePartition.PaintboxMeasure
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Measurable ranked paintbox kernels and their mixture laws -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Set

/-- Source: berestycki2009, sec. 1.1, Definition 1.2, pp. 8–10. -/
def RankedMass := {p : PMF ℕ // Antitone (fun n => p (n + 1))}

/-- Source: berestycki2009, sec. 1.1, Definition 1.2, pp. 8–10. -/
instance rankedMassMeasurableSpace : MeasurableSpace RankedMass :=
  MeasurableSpace.comap (fun s : RankedMass => fun n => s.1 n) inferInstance

/-- Source: berestycki2009, sec. 1.1, Definition 1.2, pp. 8–10. -/
theorem measurable_rankedMass_apply (i : ℕ) :
    Measurable (fun s : RankedMass => s.1 i) :=
  (measurable_pi_apply i).comp (comap_measurable (fun s : RankedMass => fun n => s.1 n))

/-- Source: berestycki2009, sec. 1.1, Definition 1.2, pp. 8–10. -/
theorem measurable_iidColourMeasure {Ω : Type*} [MeasurableSpace Ω] (p : Ω → PMF ℕ)
    (hp : ∀ i, Measurable (fun ω => p ω i)) : Measurable (fun ω => iidColourMeasure (p ω)) := by
  classical
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  intro s hs
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders s).mp hs
  have heq (ω : Ω) : iidColourMeasure (p ω) (cylinder I S) =
      ∑' x : I → ℕ, S.indicator (fun x => ∏ i : I, p ω (x i)) x := by
    change iidColourMeasure (p ω) (I.restrict ⁻¹' S) = _
    rw [← Measure.map_apply (f := I.restrict) (by fun_prop) hS]
    rw [iidColourMeasure, Measure.infinitePi_map_restrict]
    rw [← Measure.tsum_indicator_apply_singleton _ S hS]
    apply tsum_congr
    intro x
    simp only [Measure.pi_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp_rw [heq]
  apply Measurable.tsum
  intro x
  by_cases hx : x ∈ S
  · simp only [Set.indicator_of_mem hx]
    exact Finset.measurable_prod Finset.univ (fun i _ => hp (x i))
  · simp only [Set.indicator_of_notMem hx]
    exact measurable_const

/-- Source: berestycki2009, sec. 1.1, Definition 1.2, pp. 8–10. -/
theorem measurable_rankedPaintboxLaw : Measurable (fun s : RankedMass => paintboxLaw s.1) := by
  exact (Measure.measurable_map paintboxRel
    (measurable_paintboxRel (fun i => measurable_pi_apply i))).comp
      (measurable_iidColourMeasure (fun s : RankedMass => s.1) measurable_rankedMass_apply)

/-- Source: berestycki2009, sec. 1.1, Definition 1.2, pp. 8–10. -/
noncomputable def rankedPaintboxKernel : Kernel RankedMass EInf where
  toFun s := paintboxLaw s.1
  measurable' := measurable_rankedPaintboxLaw

/-- Source: berestycki2009, sec. 1.1, Definition 1.2, pp. 8–10. -/
instance rankedPaintboxKernel_isMarkovKernel : IsMarkovKernel rankedPaintboxKernel :=
  ⟨fun s => (show IsProbabilityMeasure (paintboxLaw s.1) from inferInstance)⟩

/-- Source: berestycki2009, Thm 1.1, p. 10. -/
noncomputable def rankedPaintboxMixture (ν : Measure RankedMass) : Measure EInf :=
  rankedPaintboxKernel ∘ₘ ν

/-- Source: berestycki2009, Thm 1.1, p. 10. -/
instance rankedPaintboxMixture_isProbabilityMeasure (ν : Measure RankedMass)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (rankedPaintboxMixture ν) := by
  unfold rankedPaintboxMixture
  infer_instance

/-- Source: berestycki2009, Thm 1.1, p. 10. -/
theorem rankedPaintboxMixture_apply (ν : Measure RankedMass) (A : Set EInf)
    (hA : MeasurableSet A) :
    rankedPaintboxMixture ν A = ∫⁻ s, paintboxLaw s.1 A ∂ν := by
  exact Measure.bind_apply hA rankedPaintboxKernel.aemeasurable

/-- Source: berestycki2009, Thm 1.1, p. 10. -/
theorem rankedPaintboxMixture_perm (ν : Measure RankedMass) (σ : Equiv.Perm ℕ) :
    (rankedPaintboxMixture ν).map (permAction σ) = rankedPaintboxMixture ν := by
  ext A hA
  rw [Measure.map_apply (measurable_permAction σ) hA,
    rankedPaintboxMixture_apply ν _ ((measurable_permAction σ) hA),
    rankedPaintboxMixture_apply ν A hA]
  apply lintegral_congr
  intro s
  exact (Measure.map_apply (measurable_permAction σ) hA).symm.trans
    (congrArg (fun μ : Measure EInf => μ A) (paintboxLaw_perm s.1 σ))

/-- Source: berestycki2009, Thm 1.1, p. 10. -/
theorem rankedPaintboxMixture_dirac (s : RankedMass) :
    rankedPaintboxMixture (Measure.dirac s) = paintboxLaw s.1 := by
  exact Measure.dirac_bind rankedPaintboxKernel.measurable s

end Rhone.Coalescent.ExchangeablePartition
