/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LinkedSelection.PairStep
public import Rhone.MarkovChain.TwoTypeAncestry.LayeredParentAssignment
public import Rhone.Coalescent.TwoTypeAncestry.PhysicalRosterModel

/-! # Linked neutral parents conditional on an entire finite selected offspring roster path -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeAugmented

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal

variable {P C : Type*} [MeasurableSpace P] [MeasurableSpace C] [MeasurableSingletonClass C]

noncomputable def recombiningChild (r : unitInterval) (μ : Measure (P × C)) (ν : Measure P) :
    Measure (P × C) := donorMix r μ (ν.prod (μ.map Prod.snd))

instance recombiningChild_probability (r : unitInterval) (μ : Measure (P × C)) (ν : Measure P)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : IsProbabilityMeasure (recombiningChild r μ ν) := by
  let : IsProbabilityMeasure (μ.map Prod.snd) := (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  exact donorMix_probability _ _ _

omit [MeasurableSingletonClass C] in
theorem recombiningChild_marginal (r : unitInterval) (μ : Measure (P × C)) (ν : Measure P)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (recombiningChild r μ ν).map Prod.snd = μ.map Prod.snd := by
  let : IsProbabilityMeasure (μ.map Prod.snd) := (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  ext A hA
  rw [Measure.map_apply measurable_snd hA]
  have rect : (Prod.snd : P × C → C) ⁻¹' A = Set.univ ×ˢ A := by ext; simp
  simp only [recombiningChild,donorMix,Measure.add_apply,Measure.smul_apply,smul_eq_mul]
  rw [rect,Measure.prod_prod,measure_univ,one_mul,← rect,Measure.map_apply measurable_snd hA,← add_mul]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr r.property.2) r.property.1]
  simp

theorem recombiningChild_posterior (r : unitInterval) (μ : Measure (P × C)) (ν : Measure P)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (c : C)
    (hpos : μ (Prod.snd ⁻¹' {c}) ≠ 0) :
    (cond (recombiningChild r μ ν) (Prod.snd ⁻¹' {c})).map Prod.fst =
      donorMix r ((cond μ (Prod.snd ⁻¹' {c})).map Prod.fst) ν := by
  let A := (Prod.snd : P × C → C) ⁻¹' {c}
  have hA : MeasurableSet A := measurable_snd (measurableSet_singleton _)
  have hm : recombiningChild r μ ν A = μ A := by
    simpa only [Measure.map_apply measurable_snd (measurableSet_singleton _)] using
      congrArg (fun m : Measure C => m {c}) (recombiningChild_marginal r μ ν)
  let : IsProbabilityMeasure (μ.map Prod.snd) := (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  ext S hS
  change (cond (recombiningChild r μ ν) A).map Prod.fst S = _
  simp only [donorMix,Measure.add_apply,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply measurable_fst hS,cond_apply hA]
  rw [hm]
  have hr : A ∩ Prod.fst ⁻¹' S = S ×ˢ {c} := by ext z; simp [A,and_comm]
  simp only [recombiningChild,donorMix,Measure.add_apply,Measure.smul_apply,smul_eq_mul]
  rw [hr,Measure.prod_prod,Measure.map_apply measurable_snd (measurableSet_singleton _)]
  have hcancel : (μ A)⁻¹ * μ A = 1 := ENNReal.inv_mul_cancel hpos (measure_ne_top _ _)
  change (μ A)⁻¹ * (_ * μ (S ×ˢ {c}) + _ * (ν S * μ A)) = _
  rw [mul_add]
  congr 1
  · rw [cond_apply (measurable_snd (measurableSet_singleton c))]
    change _ = _ * ((μ A)⁻¹ * μ (A ∩ Prod.fst ⁻¹' S))
    rw [hr]
    ac_rfl
  · calc
      _ = ((μ A)⁻¹ * μ A) * (ENNReal.ofReal (r:ℝ) * ν S) := by ac_rfl
      _ = _ := by rw [hcancel,one_mul]

variable {I : Type*} [Fintype I] [DecidableEq I] [Fintype P] [Fintype C] [MeasurableSingletonClass P]

theorem conditional_linked_roster_word {m : ℕ} (r : Fin m → unitInterval)
    (μ : Fin m → (I → C) → I → Measure (P × C)) (ν : Fin m → (I → C) → I → Measure P)
    [∀ t x i, IsProbabilityMeasure (μ t x i)] [∀ t x i, IsProbabilityMeasure (ν t x i)]
    (x₀ : I → C) (children : Fin m → I → C)
    (hpos : ∀ t i, μ t (precedingAdultArray x₀ children t) i (Prod.snd ⁻¹' {children t i}) ≠ 0) :
    (cond (layeredPairWordLaw (fun t x => independentParentChildArrays
      (fun i => recombiningChild (r t) (μ t x i) (ν t x i))) x₀)
      {z | ∀ t, (z t).2 = children t}).map (fun z t => (z t).1) =
      Measure.pi (fun t => Measure.pi (fun i => donorMix (r t)
        ((cond (μ t (precedingAdultArray x₀ children t) i) (Prod.snd ⁻¹' {children t i})).map Prod.fst)
        (ν t (precedingAdultArray x₀ children t) i))) := by
  have he (t : Fin m) (i : I) :
      recombiningChild (r t) (μ t (precedingAdultArray x₀ children t) i)
        (ν t (precedingAdultArray x₀ children t) i) (Prod.snd ⁻¹' {children t i}) ≠ 0 := by
    have h := congrArg (fun v : Measure C => v {children t i}) (recombiningChild_marginal (r t)
      (μ t (precedingAdultArray x₀ children t) i) (ν t (precedingAdultArray x₀ children t) i))
    simp only [Measure.map_apply measurable_snd (measurableSet_singleton _)] at h
    exact h ▸ hpos t i
  rw [conditional_layered_independentParents _ x₀ children he]
  congr 1
  funext t
  congr 1
  funext i
  exact recombiningChild_posterior _ _ _ _ (hpos t i)

open TwoTypeCapture

variable {N : ℕ}

noncomputable def physicalLinkedChild (hN : 0 < N) (w : ℝ) (hw : 0 < w) (r : unitInterval)
    (x : Fin N → Bool) : Measure (Fin N × Bool) :=
  recombiningChild r (physicalRosterPair hN w hw.le 1 0 x) (uniformParent N hN)

theorem physicalLinkedChild_selected (hN : 0 < N) (w : ℝ) (hw : 0 < w) (r : unitInterval)
    (x : Fin N → Bool) :
    (physicalLinkedChild hN w hw r x).map Prod.snd =
      bernoulliMeasure true false (rosterChildParameter w hw.le 1 0 x) :=
  (recombiningChild_marginal r _ _).trans (physicalRosterPair_map_snd hN w hw.le 1 0 x)

theorem conditional_selected_WF_linked_parents (hN : 0 < N) {m : ℕ}
    (w : Fin m → ℝ) (hw : ∀ t, 0 < w t) (r : Fin m → unitInterval)
    (x₀ : Fin N → Bool) (children : Fin m → Fin N → Bool)
    (hpos : ∀ t i, bernoulliMeasure true false
      (rosterChildParameter (w t) (hw t).le 1 0 (precedingAdultArray x₀ children t)) {children t i} ≠ 0) :
    (cond (layeredPairWordLaw (fun t x => independentParentChildArrays
      (fun _ : Fin N => physicalLinkedChild hN (w t) (hw t) (r t) x)) x₀)
      {z | ∀ t, (z t).2 = children t}).map (fun z t => (z t).1) =
      Measure.pi (fun t => Measure.pi (fun i => donorMix (r t)
        ((cond (physicalRosterPair hN (w t) (hw t).le 1 0 (precedingAdultArray x₀ children t))
          (Prod.snd ⁻¹' {children t i})).map Prod.fst)
        (uniformParent N hN))) := by
  apply conditional_linked_roster_word r
    (fun t x _ => physicalRosterPair hN (w t) (hw t).le 1 0 x)
    (fun _ _ _ => uniformParent N hN) x₀ children
  intro t i
  have h := congrArg (fun μ : Measure Bool => μ {children t i}) (physicalRosterPair_map_snd hN
    (w t) (hw t).le 1 0 (precedingAdultArray x₀ children t))
  simp only [Measure.map_apply measurable_snd (measurableSet_singleton _)] at h
  exact h ▸ hpos t i

end Rhone.MarkovChain.TwoTypeAugmented
