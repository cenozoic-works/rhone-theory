/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ExchangeablePartition.PartitionEncoding
public import Rhone.Coalescent.ExchangeablePartition.PaintboxConstruction
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Paintbox probability laws from independent colour sequences -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory

/-- Source: berestycki2009, sec. 1.1, Definition 1.2, pp. 8–10. -/
theorem measurable_paintboxRel {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ}
    (hZ : ∀ i, Measurable (Z i)) :
    Measurable (fun ω => paintboxRel (fun i => Z i ω)) := by
  classical
  apply measurable_comap_iff.mpr
  apply Measurable.of_eval
  intro p
  apply measurable_to_bool
  have hrel : {ω | encode (paintboxRel (fun i => Z i ω)) p = true} =
      {ω | p.1 = p.2 ∨ (Z p.1 ω = Z p.2 ω ∧ 1 ≤ Z p.1 ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, encode, decide_eq_true_eq]
    exact paintboxRel_rel _ _ _
  change MeasurableSet {ω | encode (paintboxRel (fun i => Z i ω)) p = true}
  rw [hrel]
  by_cases hp : p.1 = p.2
  · simp [hp]
  · simpa only [hp, false_or, Set.inter_def, Set.mem_ofPred_eq] using
      (measurableSet_eq_fun (hZ p.1) (hZ p.2)).inter
        (measurableSet_le measurable_const (hZ p.1))

/-- Source: berestycki2009, sec. 1.1, Definition 1.2, pp. 8–10. -/
noncomputable def colouringPartitionLaw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : ℕ → Ω → ℕ) : Measure EInf :=
  μ.map (fun ω => paintboxRel (fun i => Z i ω))

/-- Source: berestycki2009, sec. 1.1, Definition 1.2, pp. 8–10. -/
theorem colouringPartitionLaw_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℕ}
    (hZ : ∀ i, Measurable (Z i)) : IsProbabilityMeasure (colouringPartitionLaw μ Z) := by
  refine ⟨?_⟩
  rw [colouringPartitionLaw, Measure.map_apply (measurable_paintboxRel hZ)
    MeasurableSet.univ]
  simp

/-- Source: berestycki2009, sec. 1.1, Definition 1.2, pp. 8–10. -/
noncomputable def iidColourMeasure (p : PMF ℕ) : Measure (ℕ → ℕ) :=
  Measure.infinitePi (fun _ : ℕ => p.toMeasure)

/-- Source: berestycki2009, sec. 1.1, Definition 1.2, pp. 8–10. -/
instance iidColourMeasure_isProbabilityMeasure (p : PMF ℕ) :
    IsProbabilityMeasure (iidColourMeasure p) := by
  unfold iidColourMeasure
  infer_instance

/-- Source: berestycki2009, sec. 1.1, Definition 1.2, pp. 8–10. -/
theorem iidColourMeasure_map_eval (p : PMF ℕ) (i : ℕ) :
    (iidColourMeasure p).map (fun z => z i) = p.toMeasure :=
  Measure.infinitePi_map_eval (fun _ : ℕ => p.toMeasure) i

/-- Source: berestycki2009, sec. 1.1, Definition 1.2, pp. 8–10. -/
theorem iidColourMeasure_iIndepFun (p : PMF ℕ) :
    iIndepFun (fun i : ℕ => fun z : ℕ → ℕ => z i) (iidColourMeasure p) := by
  exact iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℕ) => x) (fun _ => measurable_id)

/-- Source: berestycki2009, sec. 1.1, Definition 1.2, pp. 8–10. -/
noncomputable def paintboxLaw (p : PMF ℕ) : Measure EInf :=
  colouringPartitionLaw (iidColourMeasure p) (fun i z => z i)

/-- Source: berestycki2009, sec. 1.1, Definition 1.2, pp. 8–10. -/
instance paintboxLaw_isProbabilityMeasure (p : PMF ℕ) :
    IsProbabilityMeasure (paintboxLaw p) :=
  colouringPartitionLaw_isProbabilityMeasure _ (fun i => measurable_pi_apply i)

/-- Source: berestycki2009, sec. 1.1, Definition 1.2, pp. 8–10. -/
theorem measurable_permAction (σ : Equiv.Perm ℕ) : Measurable (permAction σ) := by
  classical
  apply measurable_comap_iff.mpr
  apply Measurable.of_eval
  intro p
  change Measurable (fun R : EInf => encode R (σ.symm p.1, σ.symm p.2))
  exact (measurable_pi_apply _).comp (comap_measurable encode)

/-- Source: berestycki2009, sec. 1.1, Definition 1.2, pp. 8–10. -/
theorem iidColourMeasure_map_perm (p : PMF ℕ) (σ : Equiv.Perm ℕ) :
    (iidColourMeasure p).map (fun z => z ∘ σ.symm) = iidColourMeasure p := by
  have hfun : ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℕ => ℕ) σ) =
      (fun z : ℕ → ℕ => z ∘ σ.symm) := by
    funext z i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  simpa only [iidColourMeasure, hfun] using
    (Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => p.toMeasure) σ)

/-- Source: berestycki2009, sec. 1.1, Definition 1.2, pp. 8–10. -/
theorem paintboxLaw_perm (p : PMF ℕ) (σ : Equiv.Perm ℕ) :
    (paintboxLaw p).map (permAction σ) = paintboxLaw p := by
  unfold paintboxLaw colouringPartitionLaw
  rw [Measure.map_map (measurable_permAction σ)
    (measurable_paintboxRel (fun i => measurable_pi_apply i))]
  have heq : permAction σ ∘ paintboxRel = paintboxRel ∘ (fun z => z ∘ σ.symm) := by
    funext z
    exact paintboxRel_perm σ z
  change (iidColourMeasure p).map (permAction σ ∘ paintboxRel) = _
  rw [heq, ← Measure.map_map
    (measurable_paintboxRel (fun i => measurable_pi_apply i))
    (by fun_prop), iidColourMeasure_map_perm]

end Rhone.Coalescent.ExchangeablePartition
