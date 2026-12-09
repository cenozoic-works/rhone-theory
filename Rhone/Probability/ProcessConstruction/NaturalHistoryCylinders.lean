/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Process.Adapted

/-! # Extending set-integral identities from natural-filtration cylinders -/

@[expose] public section

namespace Rhone.Probability

open MeasureTheory

variable {Ω T S : Type*} [MeasurableSpace Ω] [Preorder T] [TopologicalSpace S]
  [TopologicalSpace.MetrizableSpace S] [MeasurableSpace S] [BorelSpace S]

def naturalHistoryCylinders (X : T → Ω → S) (s : T) : Set (Set Ω) :=
  (Set.preimage (fun ω (i : Set.Iic s) => X i ω)) ''
    measurableCylinders (fun _ : Set.Iic s => S)

theorem natural_eq_generateFrom_historyCylinders (X : T → Ω → S)
    (hX : ∀ t, StronglyMeasurable (X t)) (s : T) :
    (Filtration.natural X hX) s = MeasurableSpace.generateFrom (naturalHistoryCylinders X s) := by
  rw [Filtration.natural_eq_comap, ← generateFrom_measurableCylinders,
    MeasurableSpace.comap_generateFrom]
  rfl

theorem setIntegral_eq_of_naturalHistoryCylinders (X : T → Ω → S)
    (hX : ∀ t, StronglyMeasurable (X t)) (s : T) {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ A ∈ naturalHistoryCylinders X s, (∫ p in A, f p ∂μ) = ∫ p in A, g p ∂μ)
    {A : Set Ω} (hA : MeasurableSet[(Filtration.natural X hX) s] A) :
    (∫ p in A, f p ∂μ) = ∫ p in A, g p ∂μ := by
  have hUniv : (∫ p, f p ∂μ) = ∫ p, g p ∂μ := by
    have h' := h Set.univ ⟨Set.univ, univ_mem_measurableCylinders _, Set.preimage_univ⟩
    simpa only [Measure.restrict_univ] using h'
  have hPi : IsPiSystem (naturalHistoryCylinders X s) :=
    isPiSystem_measurableCylinders.comap _
  induction A, hA using MeasurableSpace.induction_on_inter
      (natural_eq_generateFrom_historyCylinders X hX s) hPi with
  | empty => simp
  | basic A hA => exact h A hA
  | compl A hA ih =>
    have hM := (Filtration.natural X hX).le s _ hA
    rw [setIntegral_compl hM hf, setIntegral_compl hM hg, hUniv, ih]
  | iUnion U hD hM ih =>
    have hM' (i : ℕ) := (Filtration.natural X hX).le s _ (hM i)
    rw [integral_iUnion hM' hD hf.integrableOn, integral_iUnion hM' hD hg.integrableOn]
    exact tsum_congr ih

end Rhone.Probability
